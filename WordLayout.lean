import Words
import Layout

namespace RookFour

private abbrev Tags (α : Type) := List (α × Nat)

section
variable {α : Type} [DecidableEq α]

private def hits (s : Tags α) (x : α) :=
  (s.filter (fun z => z.1 == x)).map Prod.snd

private def slot (l : List Nat) (k : Nat) := l[k]?.getD 0

private def inter (u v : List Nat) : Prop :=
  slot u 0 < slot v 0 ∧ slot v 0 < slot u 1 ∧ slot u 1 < slot v 1 ∧
  slot v 1 < slot u 2 ∧ slot u 2 < slot v 2 ∧
  slot v 2 < slot u 3 ∧ slot u 3 < slot v 3

private def restrict (s : Tags α) (x y : α) :=
  s.filter fun z => z.1 == x || z.1 == y

private theorem hits_length (w : List α) (x : α) :
    (hits w.zipIdx x).length = w.count x := by
  rw [List.count_eq_length_filter, ← List.zipIdx_map_fst 0 w, List.filter_map]
  simp [hits, Function.comp_def, List.zipIdx_map_fst]

private theorem restrict_letters (w : List α) (x y : α) :
    (restrict w.zipIdx x y).map Prod.fst = project w x y := by
  unfold project
  apply (List.filter_map (l := w.zipIdx) (f := Prod.fst)
    (p := fun a => a == x || a == y)).symm.trans
  rw [List.zipIdx_map_fst]
  apply List.filter_congr
  intro a _
  by_cases h : a = x <;> by_cases g : a = y <;> simp [h, g]

private theorem hits_restrict (s : Tags α) (x y : α) :
    hits (restrict s x y) x = hits s x ∧ hits (restrict s x y) y = hits s y := by
  have left (a b : Bool) : (a && (a || b)) = a := by cases a <;> rfl
  have right (a b : Bool) : (b && (a || b)) = b := by cases b <;> cases a <;> rfl
  simp [hits, restrict, left, right]

omit [DecidableEq α] in
private theorem zip_sorted (w : List α) :
    w.zipIdx.Pairwise (fun i j => i.2 < j.2) := by
  apply (List.pairwise_map (R := (· < ·)) (f := Prod.snd)).mp
  rw [List.zipIdx_map_snd]
  exact List.pairwise_lt_range' 1

private theorem restrict_length (s : Tags α) {x y : α} (hne : x ≠ y) :
    (restrict s x y).length = (hits s x).length + (hits s y).length := by
  induction s with
  | nil => rfl
  | cons z s ih =>
    by_cases hx : z.1 = x <;> by_cases hy : z.1 = y <;>
      simp_all [restrict, hits, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

omit [DecidableEq α] in
private theorem eight {s : List α} (h : s.length = 8) :
    ∃ a b c d e f g h, s = [a,b,c,d,e,f,g,h] := by
  iterate 8
    rcases s with _ | ⟨_,s⟩
    · simp at h
  cases s <;> simp_all

set_option maxHeartbeats 9000000 in
private theorem eight_order {s : Tags α} {x y : α} (hne : x ≠ y)
    (hs : s.Pairwise (fun i j => i.2 < j.2))
    (hm : ∀ z ∈ s, z.1 = x ∨ z.1 = y)
    (hl : s.length = 8) (hx : (hits s x).length = 4) (hy : (hits s y).length = 4) :
    inter (hits s x) (hits s y) ↔ s.map Prod.fst = [x,y,x,y,x,y,x,y] := by
  obtain ⟨⟨a,i⟩, ⟨b,j⟩, ⟨c,k⟩, ⟨d,l⟩, ⟨e,m⟩, ⟨f,n⟩, ⟨g,o⟩, ⟨h,p⟩, rfl⟩ := eight hl
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hs
  have ha := hm (a,i) (by simp)
  have hb := hm (b,j) (by simp)
  have hc := hm (c,k) (by simp)
  have hd := hm (d,l) (by simp)
  have he := hm (e,m) (by simp)
  have hf := hm (f,n) (by simp)
  have hg := hm (g,o) (by simp)
  have hh := hm (h,p) (by simp)
  clear hm
  dsimp only at ha hb hc hd he hf hg hh
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
    rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;>
    rcases hg with rfl | rfl <;> rcases hh with rfl | rfl <;>
    simp_all [hits, inter, slot, Ne.symm] <;> omega

private theorem inter_iff (w : List α) {x y : α} (hne : x ≠ y)
    (hx : w.count x = 4) (hy : w.count y = 4) :
    inter (hits w.zipIdx x) (hits w.zipIdx y) ↔ project w x y = [x,y,x,y,x,y,x,y] := by
  let s : Tags α := restrict w.zipIdx x y
  obtain ⟨ex, ey⟩ := hits_restrict w.zipIdx x y
  have hx' := (hits_length w x).trans hx
  have hy' := (hits_length w y).trans hy
  have hs : s.Pairwise (fun i j => i.2 < j.2) :=
    (zip_sorted w).sublist List.filter_sublist
  have hm (z) (hz : z ∈ s) : z.1 = x ∨ z.1 = y := by
    simpa using (List.mem_filter.mp hz).2
  have hlen : s.length = 8 := by rw [restrict_length _ hne, hx', hy']
  have h := eight_order hne hs hm hlen ((congrArg List.length ex).trans hx')
    ((congrArg List.length ey).trans hy')
  simpa only [s, ex, ey, restrict_letters] using h

private theorem hits_sorted (w : List α) (x : α) :
    (hits w.zipIdx x).Pairwise (· < ·) :=
  List.pairwise_map.mpr ((zip_sorted w).sublist List.filter_sublist)

private theorem slot_lt {s : List Nat} (hs : s.Pairwise (· < ·)) {i j : Nat}
    (h : i < j) (hj : j < s.length) : slot s i < slot s j := by
  have hi := Nat.lt_trans h hj
  simpa [slot, List.getElem?_eq_getElem, hi, hj] using
    hs.rel_getElem_of_lt hi hj h

private theorem letter_at_slot (w : List α) (x : α) (k : Nat)
    (hk : k < (hits w.zipIdx x).length) : w[slot (hits w.zipIdx x) k]? = some x := by
  have hm : slot (hits w.zipIdx x) k ∈ hits w.zipIdx x := by
    simp [slot, hk]
  obtain ⟨⟨y,i⟩, hi, he⟩ := List.mem_map.mp hm
  obtain ⟨hi, hxy⟩ := List.mem_filter.mp hi
  simp at hxy
  subst y
  exact he ▸ List.mk_mem_zipIdx_iff_getElem?.mp hi

/-- Extract genuine occurrence positions from the twenty distinguished letters. -/
theorem wordToLayout (w : List α) (cell : Nat → α)
    (distinct : ∀ i j, i < 20 → j < 20 → cell i = cell j → i = j)
    (uniform : ∀ i, i < 20 → w.count (cell i) = 4)
    (graph : ∀ i j, i < 20 → j < 20 → i ≠ j →
      (alternates 4 w (cell i) (cell j) ↔ Adj i j)) : Nonempty Layout := by
  let s := fun i => hits w.zipIdx (cell i)
  let p := fun a => slot (s (a / 4)) (a % 4)
  have len (i) (hi : i < 20) : (s i).length = 4 := (hits_length ..).trans (uniform i hi)
  have atOcc (i k : Nat) (hk : k < 4) : p (4*i+k) = slot (s i) k := by
    simp only [p]
    rw [show (4*i+k)/4 = i by omega, show (4*i+k)%4 = k by omega]
  constructor
  refine { pos := p, distinct := ?_, ordered := ?_, represents := ?_ }
  · intro a b ha hb hab he
    have la := len (a/4) (by omega)
    have lb := len (b/4) (by omega)
    have ea := letter_at_slot w (cell (a/4)) (a%4) (by change a%4 < (s (a/4)).length; omega)
    have eb := letter_at_slot w (cell (b/4)) (b%4) (by change b%4 < (s (b/4)).length; omega)
    change w[p a]? = _ at ea
    change w[p b]? = _ at eb
    rw [he] at ea
    have eqv := distinct (a/4) (b/4) (by omega) (by omega) (Option.some.inj (ea.symm.trans eb))
    change slot (s (a/4)) (a%4) = slot (s (b/4)) (b%4) at he
    rw [eqv] at he
    have ord := hits_sorted w (cell (b/4))
    change (s (b/4)).Pairwise (· < ·) at ord
    by_cases h : a%4 < b%4
    · exact (Nat.ne_of_lt (slot_lt ord h (by omega))) he
    · exact (Nat.ne_of_lt (slot_lt ord (show b%4 < a%4 by omega) (by omega))) he.symm
  · intro x hx
    have h := len x hx
    change p (4*x+0) < p (4*x+1) ∧ p (4*x+1) < p (4*x+2) ∧ p (4*x+2) < p (4*x+3)
    simp only [atOcc _ _ (by decide : 0 < 4), atOcc _ _ (by decide : 1 < 4),
      atOcc _ _ (by decide : 2 < 4), atOcc _ _ (by decide : 3 < 4)]
    exact ⟨slot_lt (hits_sorted ..) (by decide) (by change 1 < (s x).length; omega),
           slot_lt (hits_sorted ..) (by decide) (by change 2 < (s x).length; omega),
           slot_lt (hits_sorted ..) (by decide) (by change 3 < (s x).length; omega)⟩
  · intro x y hx hy hxy
    have ne : cell x ≠ cell y := fun e => hxy (distinct x y hx hy e)
    have eqC (i j) : Chain p i j ↔ inter (s i) (s j) := by
      unfold Chain inter
      have zero (v) : p (4*v) = slot (s v) 0 := atOcc v 0 (by decide)
      simp only [zero, atOcc _ 1 (by decide), atOcc _ 2 (by decide), atOcc _ 3 (by decide)]
    rw [eqC, eqC, inter_iff w ne (uniform _ hx) (uniform _ hy),
      inter_iff w ne.symm (uniform _ hy) (uniform _ hx)]
    have swap : project w (cell y) (cell x) = project w (cell x) (cell y) := by
      simp [project, or_comm]
    rw [swap]
    exact graph x y hx hy hxy
end
end RookFour
