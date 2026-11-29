import WordLayout
import Normalize
import FiveColumnCertificate
import FiveConstruction

namespace RookFour

/-- Every four-row board of width at least five contains the five-column obstruction. -/
theorem noFourFromFive (n : Nat) (hn : 5 ≤ n) (w : List (Cell n)) :
    ¬ Represents 4 n w := by
  intro h
  let cell (i : Nat) : Cell n := (⟨i / 5 % 4, by omega⟩, ⟨i % 5, by omega⟩)
  have inj (i j : Nat) (hi : i < 20) (hj : j < 20) (he : cell i = cell j) : i = j := by
    have hr := congrArg (fun p : Cell n => p.1.val) he
    have hc := congrArg (fun p : Cell n => p.2.val) he
    dsimp [cell] at hr hc
    omega
  obtain ⟨l⟩ := wordToLayout w cell inj (fun i _ => h.1 (cell i).1 (cell i).2) (by
    intro i j hi hj ne
    have neq : cell i ≠ cell j := fun e => ne (inj _ _ hi hj e)
    apply (h.2 (cell i).1 (cell j).1 (cell i).2 (cell j).2 neq).trans
    simp only [cell, Fin.mk.injEq, Adj]
    rw [Nat.mod_eq_of_lt (by omega : i/5 < 4), Nat.mod_eq_of_lt (by omega : j/5 < 4)])
  obtain ⟨sorted⟩ := l.normalize
  exact Certificate.noLayout sorted

/-- Width five is the first width at or above four at which four copies fail. -/
theorem threshold :
    Represents 4 4 fourByFour ∧
    (∀ n, 5 ≤ n → ∀ w : List (Cell n), ¬ Represents 4 n w) ∧
    (∀ n, Represents 5 n (Five.boardWord n)) :=
  ⟨fourByFour_represents, noFourFromFive, Five.fiveForAllWidths⟩

#print axioms threshold
end RookFour
