import Layout

namespace RookFour

/-- Enumerate a finite interval in strict key order. Only indices below d are used. -/
private theorem rankOrder (d : Nat) (f : Nat → Nat)
    (inj : ∀ a b, a < d → b < d → f a = f b → a = b) :
    ∃ p : Nat → Nat, (∀ i, i < d → p i < d) ∧
      (∀ i j, i < d → j < d → p i = p j → i = j) ∧
      (∀ i j, i < j → j < d → f (p i) < f (p j)) := by
  let cmp := fun a b => decide (f a ≤ f b)
  let l := (List.range d).mergeSort cmp
  have perm : l.Perm (List.range d) := List.mergeSort_perm ..
  have len : l.length = d := by simpa using perm.length_eq
  have nd : l.Nodup := perm.symm.nodup List.nodup_range
  have sorted : l.Pairwise (fun a b => cmp a b = true) :=
    List.pairwise_mergeSort (by simp [cmp]; omega) (by simp [cmp]; omega) _
  let p := fun (i : Nat) => l[i]?.getD 0
  have atP (i) (hi : i < d) : p i = l[i]'(by omega) := by simp [p, show i < l.length by omega]
  have bound (i) (hi : i < d) : p i < d := by
    apply List.mem_range.mp
    apply perm.mem_iff.mp
    rw [atP i hi]
    exact List.getElem_mem ..
  have one (i j) (hi : i < d) (hj : j < d) (h : p i = p j) : i = j := by
    rw [atP i hi, atP j hj] at h
    exact nd.getElem_inj.mp h
  refine ⟨p, bound, one, ?_⟩
  intro i j hij hj
  have hi : i < d := by omega
  have le : f (p i) ≤ f (p j) := by
    rw [atP i hi, atP j hj]
    exact of_decide_eq_true (sorted.rel_getElem_of_lt (by omega) (by omega) hij)
  exact Nat.lt_of_le_of_ne le (fun h =>
    Nat.ne_of_lt hij (one i j hi hj (inj _ _ (bound _ hi) (bound _ hj) h)))

/-- Relabel columns by their first positions in row zero, then relabel the remaining
rows by their first positions in the new column zero. Both operations preserve adjacency. -/
theorem Layout.normalize (w : Layout) : Nonempty SortedLayout := by
  obtain ⟨col, cb, ci, cs⟩ := rankOrder 5 (fun c => w.pos (4*c)) (by
    intro a b ha hb he
    apply Classical.byContradiction
    intro h
    exact w.distinct _ _ (by omega) (by omega) (by omega) he)
  have c0 := cb 0 (by decide)
  obtain ⟨tail, tb, ti, ts⟩ := rankOrder 3 (fun r => w.pos (4*(5*(r+1)+col 0))) (by
    intro a b ha hb he
    apply Classical.byContradiction
    intro h
    exact w.distinct _ _ (by omega) (by omega) (by omega) he)
  let row := fun (r : Nat) => if r = 0 then 0 else tail (r-1)+1
  have rb (r : Nat) (h : r < 4) : row r < 4 := by
    cases r with
    | zero => simp [row]
    | succ r =>
      have := tb r (by omega)
      simp [row]
      omega
  have ri (r s : Nat) (hr : r < 4) (hs : s < 4) (he : row r = row s) : r = s := by
    cases r with
    | zero => cases s <;> simp [row] at he ⊢
    | succ r =>
      cases s with
      | zero => simp [row] at he
      | succ s =>
        simp [row] at he
        exact congrArg Nat.succ (ti _ _ (by omega) (by omega) he)
  let cell := fun x => 5*row (x/5) + col (x%5)
  have divC (x : Nat) : cell x / 5 = row (x/5) := by
    have := cb (x%5) (by omega)
    dsimp [cell]; omega
  have modC (x : Nat) : cell x % 5 = col (x%5) := by
    have := cb (x%5) (by omega)
    dsimp [cell]; omega
  have bounded (x : Nat) (hx : x < 20) : cell x < 20 := by
    have := rb (x/5) (by omega)
    have := cb (x%5) (by omega)
    dsimp [cell]; omega
  have sameCell (x y : Nat) (hx : x < 20) (hy : y < 20) (h : cell x = cell y) : x = y := by
    have hr := (divC x).symm.trans ((congrArg (· / 5) h).trans (divC y))
    have hc := (modC x).symm.trans ((congrArg (· % 5) h).trans (modC y))
    have := ri _ _ (by omega) (by omega) hr
    have := ci _ _ (by omega) (by omega) hc
    omega
  have adj (x y : Nat) (hx : x < 20) (hy : y < 20) : Adj (cell x) (cell y) ↔ Adj x y := by
    simp only [Adj, divC, modC]
    constructor
    · rintro (h|h)
      · exact .inl (ri _ _ (by omega) (by omega) h)
      · exact .inr (ci _ _ (by omega) (by omega) h)
    · rintro (h|h)
      · exact .inl (congrArg row h)
      · exact .inr (congrArg col h)
  let idx := fun a => 4*cell (a/4)+a%4
  have offset (x k : Nat) (hk : k < 4) : idx (4*x+k) = 4*cell x+k := by
    simp only [idx, show (4*x+k)/4 = x by omega, show (4*x+k)%4 = k by omega]
  have base (x : Nat) : idx (4*x) = 4*cell x := offset x 0 (by decide)
  have chain (x y : Nat) : Chain (fun a => w.pos (idx a)) x y ↔ Chain w.pos (cell x) (cell y) := by
    simp only [Chain, base, offset _ 1 (by decide), offset _ 2 (by decide), offset _ 3 (by decide)]
  refine ⟨{ pos := fun a => w.pos (idx a), distinct := ?_, ordered := ?_, represents := ?_,
            rowSorted := ?_, colSorted := ?_ }⟩
  · intro a b ha hb hn
    have ba := bounded (a/4) (by omega)
    have bb := bounded (b/4) (by omega)
    apply w.distinct _ _ (by dsimp [idx]; omega) (by dsimp [idx]; omega)
    intro he
    dsimp [idx] at he
    have hc : cell (a/4) = cell (b/4) := by omega
    have := sameCell _ _ (by omega) (by omega) hc
    omega
  · intro x hx
    simpa only [base, offset _ 1 (by decide), offset _ 2 (by decide), offset _ 3 (by decide)]
      using w.ordered (cell x) (bounded x hx)
  · intro x y hx hy hn
    rw [chain, chain, w.represents _ _ (bounded x hx) (bounded y hy) (fun e => hn (sameCell _ _ hx hy e)), adj _ _ hx hy]
  · intro c hc
    simp only [base]
    have first (i : Nat) (hi : i < 5) : cell i = col i := by
      simp only [cell, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
      simp [row]
    rw [first c (by omega), first (c+1) (by omega)]
    exact cs c (c+1) (by omega) (by omega)
  · intro r low high
    have first (s : Nat) (hs : 1 ≤ s) : idx (20*s) = 4*(5*(tail (s-1)+1)+col 0) := by
      rw [show 20*s = 4*(5*s) by omega, base]
      simp only [cell, show (5*s)/5 = s by omega, show (5*s)%5 = 0 by omega]
      simp [row, show s ≠ 0 by omega]
    rw [first r low, first (r+1) (by omega)]
    exact ts (r-1) (r+1-1) (by omega) (by omega)
end RookFour
