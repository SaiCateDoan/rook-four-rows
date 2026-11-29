import Threshold
import Uniformity
import WordTheorem

namespace RookFour

/-- The previous three-row obstruction uses natural-number labels. -/
private def code (p : Cell 4) := 4*p.1.val + p.2.val
private theorem code_inj (x y : Cell 4) (e : code x = code y) : x = y := by
  have hx := x.2.isLt
  have hy := y.2.isLt
  unfold code at e
  apply Prod.ext <;> apply Fin.ext <;> omega

private theorem code_count (w : List (Cell 4)) (x : Cell 4) :
    (w.map code).count (code x) = w.count x := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    by_cases e : a = x
    · simp [e, ih]
    · have h : code a ≠ code x := fun eq => e (code_inj _ _ eq)
      simp [ih, e, h]

private theorem code_project (w : List (Cell 4)) (x y : Cell 4) :
    Rook.project (w.map code) (code x) (code y) = (project w x y).map code := by
  unfold Rook.project project
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro a _
  by_cases ex : a = x <;> by_cases ey : a = y <;>
    simp_all [show ∀ p q, code p = code q ↔ p = q from
      fun p q => ⟨code_inj p q, congrArg code⟩]

private theorem code_alternates (w : List (Cell 4)) (x y : Cell 4) :
    Rook.Alternates (w.map code) (code x) (code y) ↔ alternates 3 w x y := by
  unfold Rook.Alternates alternates
  rw [code_project]
  change ((project w x y).map code = [x,y,x,y,x,y].map code ∨
    (project w x y).map code = [y,x,y,x,y,x].map code) ↔ _
  simp only [List.map_inj_right code_inj]
  rfl

private theorem noThreeSquare (w : List (Cell 4)) : ¬ Represents 3 4 w := by
  intro h
  let cell (i : Nat) : Cell 4 := (⟨i/4%4, by omega⟩, ⟨i%4, by omega⟩)
  have enc (i : Nat) (hi : i < 12) : code (cell i) = i := by dsimp [code, cell]; omega
  apply Rook.noThreeUniformRookWord (w.map code)
  · intro i hi
    rw [← enc i hi, code_count]
    exact h.1 _ _
  · intro i j hi hj ne
    have hc : cell i ≠ cell j := by
      intro e
      exact ne ((enc i hi).symm.trans ((congrArg code e).trans (enc j hj)))
    have eqv := (code_alternates w (cell i) (cell j)).trans (h.2 _ _ _ _ hc)
    rw [enc i hi, enc j hj] at eqv
    apply eqv.trans
    simp only [Fin.mk.injEq, Rook.Adj]
    rw [Nat.mod_eq_of_lt (by omega : i/4 < 4), Nat.mod_eq_of_lt (by omega : j/4 < 4)]

/-- k is the smallest positive uniformity of a word representing the four-row board. -/
def HasRepresentationNumber (n k : Nat) : Prop :=
  0 < k ∧ (∃ w, Represents k n w) ∧ ∀ j, 0 < j → j < k → ¬ ∃ w, Represents j n w

theorem exactFourByFour : HasRepresentationNumber 4 4 := by
  refine ⟨by decide, ⟨fourByFour, fourByFour_represents⟩, ?_⟩
  intro j pos small h
  obtain ⟨w, hw⟩ := raiseTo pos (by omega : j ≤ 3) h
  exact noThreeSquare w hw

theorem exactFromFive (n : Nat) (hn : 5 ≤ n) : HasRepresentationNumber n 5 := by
  refine ⟨by decide, ⟨Five.boardWord n, Five.fiveForAllWidths n⟩, ?_⟩
  intro j pos small h
  obtain ⟨w, hw⟩ := raiseTo pos (by omega : j ≤ 4) h
  exact noFourFromFive n hn w hw

#print axioms exactFourByFour
#print axioms exactFromFive
end RookFour
