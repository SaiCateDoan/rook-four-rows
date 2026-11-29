import Std

namespace RookFour

def Adj (x y : Nat) : Prop := x / 5 = y / 5 ∨ x % 5 = y % 5
instance (x y : Nat) : Decidable (Adj x y) :=
  inferInstanceAs (Decidable (_ ∨ _))

def Chain (pos : Nat → Nat) (x y : Nat) : Prop :=
  pos (4*x) < pos (4*y) ∧ pos (4*y) < pos (4*x+1) ∧
  pos (4*x+1) < pos (4*y+1) ∧ pos (4*y+1) < pos (4*x+2) ∧
  pos (4*x+2) < pos (4*y+2) ∧ pos (4*y+2) < pos (4*x+3) ∧
  pos (4*x+3) < pos (4*y+3)

structure Layout where
  pos : Nat → Nat
  distinct : ∀ a b, a < 80 → b < 80 → a ≠ b → pos a ≠ pos b
  ordered : ∀ x, x < 20 → pos (4*x) < pos (4*x+1) ∧ pos (4*x+1) < pos (4*x+2) ∧
    pos (4*x+2) < pos (4*x+3)
  represents : ∀ x y, x < 20 → y < 20 → x ≠ y →
    ((Chain pos x y ∨ Chain pos y x) ↔ Adj x y)

/-- Label the columns in first-occurrence order in row 0. Keep row 0 fixed and
label the other three rows in first-occurrence order in the new column 0. -/
structure SortedLayout extends Layout where
  rowSorted : ∀ c, c < 4 → pos (4*c) < pos (4*(c+1))
  colSorted : ∀ r, 1 ≤ r → r < 3 → pos (20*r) < pos (20*(r+1))

namespace SortedLayout
abbrev B (w : SortedLayout) (a b : Nat) := w.pos a < w.pos b
theorem force (w : SortedLayout) (a b : Nat) (ha : a < 80) (hb : b < 80) (hab : a ≠ b)
    (h : w.B b a → False) : w.B a b :=
  Nat.lt_of_le_of_ne (Nat.le_of_not_gt h) (w.distinct a b ha hb hab)
theorem cycle (w : SortedLayout) {a b c : Nat} (p : w.B a b) (q : w.B b c) (r : w.B c a) :
    False := Nat.lt_asymm (Nat.lt_trans p q) r
theorem edgeChain (w : SortedLayout) (x y : Nat) (hx : x < 20) (hy : y < 20)
    (hne : x ≠ y) (hadj : Adj x y) (h : w.B (4*x) (4*y)) : Chain w.pos x y := by
  rcases (w.represents x y hx hy hne).mpr hadj with forward | backward
  · exact forward
  · exact (Nat.lt_asymm h backward.1).elim
theorem nonedge (w : SortedLayout) (x y : Nat) (hx : x < 20) (hy : y < 20)
    (hne : x ≠ y) (hn : ¬Adj x y) (h : Chain w.pos x y) : False :=
  hn ((w.represents x y hx hy hne).mp (.inl h))
end SortedLayout
end RookFour
