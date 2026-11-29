import Words

namespace RookFour

/-- List the distinct letters in the order of their last occurrences. -/
private def lasts [DecidableEq α] : List α → List α
  | [] => []
  | a :: w => if a ∈ w then lasts w else a :: lasts w

private theorem count_lasts [DecidableEq α] (w : List α) (x : α) :
    (lasts w).count x = if x ∈ w then 1 else 0 := by
  induction w with
  | nil => simp [lasts]
  | cons a w ih =>
    by_cases e : a=x <;> by_cases h : a ∈ w <;> simp_all [lasts, Ne.symm]

private theorem filter_lasts [DecidableEq α] (w : List α) (p : α → Bool) :
    (lasts w).filter p = lasts (w.filter p) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    by_cases h : a ∈ w <;> by_cases hp : p a <;>
      simp [lasts, h, hp, List.mem_filter, ih]

private theorem pair_snoc {α : Type} (k : Nat) (x y : α) :
    repeatedPair (k+1) x y = repeatedPair k x y ++ [x,y] := by
  simp [repeatedPair, List.replicate_succ']

private theorem pair_length {α : Type} (k : Nat) (x y : α) :
    (repeatedPair k x y).length = k*2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pair_snoc, List.length_append, ih]; simp; omega

private theorem lasts_pair [DecidableEq α] (k : Nat) (x y : α) (h : x ≠ y) :
    lasts (repeatedPair (k+1) x y) = [x,y] := by
  induction k with
  | zero => simp [repeatedPair, lasts, h]
  | succ k ih =>
    have mem (z : α) (hz : z = x ∨ z = y) : z ∈ repeatedPair (k+1) x y := by
      rw [pair_snoc]
      rcases hz with rfl|rfl <;> simp
    change lasts (x :: y :: repeatedPair (k+1) x y) = _
    simp [lasts, mem x (Or.inl rfl), mem y (Or.inr rfl), ih]

private theorem length_project [DecidableEq α] (w : List α) (x y : α) (h : x ≠ y) :
    (project w x y).length = w.count x + w.count y := by
  induction w with
  | nil => simp [project]
  | cons a w ih =>
    unfold project at *
    by_cases e : a=x <;> by_cases f : a=y <;>
      simp_all [Ne.symm] <;> omega

/-- Appending the final permutation adds one occurrence to every letter and
preserves every adjacency and nonadjacency. -/
theorem raiseUniform {k n : Nat} (hk : 0 < k) (w : List (Cell n)) (h : Represents k n w) :
    ∃ v, Represents (k+1) n v := by
  refine ⟨w ++ lasts w, ?_, ?_⟩
  · intro r i
    have hc := h.1 r i
    have hm : (r,i) ∈ w := List.count_pos_iff.mp (by omega : 0 < w.count (r,i))
    simp [List.count_append, count_lasts, hm, hc]
  · intro r s i j hne
    let x : Cell n := (r,i)
    let y : Cell n := (s,j)
    have ne : x ≠ y := hne
    have kc : (project w x y).length = k*2 := by
      rw [length_project _ _ _ ne, h.1 r i, h.1 s j]; omega
    have pr : project (w ++ lasts w) x y = project w x y ++ lasts (project w x y) := by
      simp [project, List.filter_append, filter_lasts]
    apply Iff.trans _ (h.2 r s i j hne)
    change alternates (k+1) (w ++ lasts w) x y ↔ alternates k w x y
    unfold alternates
    rw [pr]
    have truncate (a b : Cell n) (e : project w x y ++ lasts (project w x y) = repeatedPair (k+1) a b) :
        project w x y = repeatedPair k a b := by
      rw [pair_snoc] at e
      have t := congrArg (List.take (k*2)) e
      simpa [List.take_append, kc, pair_length] using t
    constructor
    · rintro (e|e)
      · exact Or.inl (truncate _ _ e)
      · exact Or.inr (truncate _ _ e)
    · cases k with
      | zero => omega
      | succ k =>
        rintro (e|e)
        · left; rw [e, lasts_pair _ _ _ ne, pair_snoc (k+1)]
        · right; rw [e, lasts_pair _ _ _ (Ne.symm ne), pair_snoc (k+1)]

theorem raiseTo {n k m : Nat} (hk : 0 < k) (hkm : k ≤ m)
    (hw : ∃ w, Represents k n w) : ∃ w, Represents m n w := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : k = m+1
    · simpa [← h] using hw
    · obtain ⟨w, h⟩ := ih (by omega)
      exact raiseUniform (by omega) w h

end RookFour
