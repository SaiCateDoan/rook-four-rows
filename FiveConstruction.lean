import Words

namespace RookFour.Five

def sweep (cols : List α) (rows : List (Fin 4)) : List (Fin 4 × α) :=
  cols.flatMap fun i => rows.map fun r => (r,i)

/-- Theorem 10 of Broere–Zantema with k=2 and four layers. -/
def word (cols : List α) : List (Fin 4 × α) :=
  sweep cols [0] ++ sweep cols [1,2,3,0] ++ sweep cols [1] ++ sweep cols [2,3,0,1] ++
  sweep cols [2] ++ sweep cols [3,0,1,2] ++ sweep cols [3] ++ sweep cols [0,1,2,3]

def boardWord (n : Nat) := word (List.finRange n)

private theorem rows (r : Fin 4) : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by revert r; decide

private theorem filter_sweep (p : α → Bool) (cols : List α) (rows : List (Fin 4)) :
    (sweep cols rows).filter (fun a => p a.2) = sweep (cols.filter p) rows := by
  induction cols with
  | nil => simp [sweep]
  | cons i cols ih =>
    have yes : rows.filter (fun _ => true) = rows := List.filter_eq_self.mpr (by simp)
    have no : rows.filter (fun _ => false) = [] := by simp
    unfold sweep at ih
    by_cases h : p i <;>
      simp [sweep, List.filter_map, Function.comp_def, h, ih, yes, no]

private theorem filter_word (p : α → Bool) (cols : List α) :
    (word cols).filter (fun a => p a.2) = word (cols.filter p) := by
  simp [word, List.filter_append, filter_sweep]

private theorem project_filter [DecidableEq α] (w : List ((Fin 4 × α))) (p : α → Bool)
    (x y : (Fin 4 × α)) (hx : p x.2) (hy : p y.2) :
    project (w.filter (fun a => p a.2)) x y = project w x y := by
  unfold project
  rw [List.filter_filter]
  apply List.filter_congr
  intro z _
  by_cases h : z = x ∨ z = y
  · rcases h with rfl | rfl <;> simp [hx, hy]
  · simp [h]

private theorem single_column {cols : List α} (hd : cols.Nodup)
    (hm : ∀ k, k ∈ cols ↔ k = i) : cols = [i] := by
  have hi := (hm i).mpr rfl
  cases cols with
  | nil => simp at hi
  | cons a tail =>
    obtain rfl := (hm a).mp (by simp)
    cases tail with
    | nil => rfl
    | cons b rest =>
      have := (hm b).mp (by simp)
      simp_all

private theorem two_columns {cols : List α} (hd : cols.Nodup) (hne : i ≠ j)
    (hm : ∀ k, k ∈ cols ↔ k = i ∨ k = j) : cols = [i,j] ∨ cols = [j,i] := by
  cases cols with
  | nil => simpa using (hm i).mpr (Or.inl rfl)
  | cons a tail =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp hd
    rcases (hm a).mp (by simp) with rfl | rfl
    · left
      congr 1
      apply single_column ht
      intro k
      specialize hm k
      simp at hm
      grind
    · right
      congr 1
      apply single_column ht
      intro k
      specialize hm k
      simp at hm
      grind

private theorem one_count [DecidableEq α] (i : α) (r : Fin 4) :
    (word [i]).count (r,i) = 5 := by
  rcases rows r with rfl | rfl | rfl | rfl <;> simp +decide [word, sweep]

private theorem one_alternates [DecidableEq α] (i : α) (r s : Fin 4) (h : r ≠ s) :
    alternates 5 (word [i]) (r,i) (s,i) := by
  rcases rows r with rfl | rfl | rfl | rfl <;>
    rcases rows s with rfl | rfl | rfl | rfl <;> simp_all +decide [alternates, repeatedPair, project, word, sweep]

private theorem two_alternates [DecidableEq α] (i j : α) (h : i ≠ j) (r s : Fin 4) :
    alternates 5 (word [i,j]) (r,i) (s,j) ↔ r = s := by
  rcases rows r with rfl | rfl | rfl | rfl <;>
    rcases rows s with rfl | rfl | rfl | rfl <;> simp_all +decide [alternates, repeatedPair, project, word, sweep, Ne.symm]

private theorem alternates_comm [DecidableEq α] (w : List α) (x y : α) :
    alternates 5 w x y ↔ alternates 5 w y x := by
  have eqp : project w y x = project w x y := by simp [project, or_comm]
  unfold alternates
  rw [eqp, or_comm]

private theorem restrict_alternating [DecidableEq α] (cols : List α) (p : α → Bool)
    (x y : (Fin 4 × α)) (hx : p x.2) (hy : p y.2) :
    alternates 5 (word cols) x y ↔ alternates 5 (word (cols.filter p)) x y := by
  rw [← filter_word]
  simp only [alternates, repeatedPair, project_filter _ _ _ _ hx hy]

private theorem keep_single (n : Nat) (i : Fin n) :
    (List.finRange n).filter (fun k => decide (k = i)) = [i] := by
  apply single_column ((List.nodup_finRange n).sublist List.filter_sublist)
  simp [List.mem_filter, List.mem_finRange]

/-- The eight sweeps give a five-uniform word for every width. -/
theorem fiveForAllWidths (n : Nat) : Represents 5 n (boardWord n) := by
  constructor
  · intro r i
    let p := fun k => decide (k = i)
    have hi : p i := by simp [p]
    calc
      (boardWord n).count (r,i) =
          ((word (List.finRange n)).filter (fun a => p a.2)).count (r,i) :=
        (List.count_filter (p := fun a : Cell n => p a.2) hi).symm
      _ = (word [i]).count (r,i) := by rw [filter_word, keep_single]
      _ = 5 := one_count i r
  · intro r s i j hne
    change alternates 5 (word (List.finRange n)) (r,i) (s,j) ↔ r = s ∨ i = j
    by_cases hij : i = j
    · subst j
      rw [restrict_alternating _ (fun k => decide (k = i)) _ _ (by simp) (by simp),
        keep_single]
      have hrs : r ≠ s := by intro h; exact hne (by simp [h])
      simp [one_alternates i r s hrs]
    · let p := fun k => decide (k = i ∨ k = j)
      have hi : p i := by simp [p]
      have hj : p j := by simp [p]
      rw [restrict_alternating _ p _ _ hi hj]
      have nodup := (List.nodup_finRange n).sublist (List.filter_sublist (p := p))
      have mem (k : Fin n) : k ∈ (List.finRange n).filter p ↔ k = i ∨ k = j := by
        simp [List.mem_filter, p, List.mem_finRange]
      rcases two_columns nodup hij mem with forward | backward
      · simp [forward, two_alternates i j hij, hij]
      · rw [backward, alternates_comm, two_alternates j i (Ne.symm hij)]
        simp [hij, eq_comm]

#print axioms fiveForAllWidths
end RookFour.Five
