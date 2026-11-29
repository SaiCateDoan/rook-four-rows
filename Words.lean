import Std

namespace RookFour

abbrev Cell (n : Nat) := Fin 4 × Fin n

def project {α : Type} [DecidableEq α] (w : List α) (x y : α) : List α :=
  w.filter fun a => decide (a = x ∨ a = y)

def repeatedPair {α : Type} (k : Nat) (x y : α) : List α :=
  (List.replicate k [x,y]).flatten

def alternates {α : Type} [DecidableEq α] (k : Nat) (w : List α) (x y : α) : Prop :=
  project w x y = repeatedPair k x y ∨ project w x y = repeatedPair k y x

private instance [DecidableEq α] (k : Nat) (w : List α) (x y : α) :
    Decidable (alternates k w x y) := inferInstanceAs (Decidable (_ ∨ _))

def Represents (k n : Nat) (w : List (Cell n)) : Prop :=
  (∀ r c, w.count (r,c) = k) ∧
  (∀ (r s : Fin 4) (i j : Fin n), (r,i) ≠ (s,j) →
    (alternates k w (r,i) (s,j) ↔ r = s ∨ i = j))

def fourByFour : List (Cell 4) :=
  [
    ⟨0,0⟩, ⟨1,0⟩, ⟨2,0⟩, ⟨3,0⟩, ⟨0,1⟩, ⟨1,1⟩, ⟨2,1⟩, ⟨3,1⟩,
    ⟨0,2⟩, ⟨1,2⟩, ⟨2,2⟩, ⟨3,2⟩, ⟨0,3⟩, ⟨0,0⟩, ⟨0,1⟩, ⟨0,2⟩,
    ⟨1,3⟩, ⟨2,3⟩, ⟨3,3⟩, ⟨0,3⟩, ⟨1,0⟩, ⟨2,0⟩, ⟨3,0⟩, ⟨0,0⟩,
    ⟨1,1⟩, ⟨2,1⟩, ⟨3,1⟩, ⟨0,1⟩, ⟨1,2⟩, ⟨1,3⟩, ⟨1,0⟩, ⟨1,1⟩,
    ⟨2,2⟩, ⟨3,2⟩, ⟨0,2⟩, ⟨1,2⟩, ⟨2,3⟩, ⟨3,3⟩, ⟨0,3⟩, ⟨1,3⟩,
    ⟨2,0⟩, ⟨3,0⟩, ⟨0,0⟩, ⟨1,0⟩, ⟨2,1⟩, ⟨2,2⟩, ⟨2,3⟩, ⟨2,0⟩,
    ⟨3,1⟩, ⟨0,1⟩, ⟨1,1⟩, ⟨2,1⟩, ⟨3,2⟩, ⟨0,2⟩, ⟨1,2⟩, ⟨2,2⟩,
    ⟨3,3⟩, ⟨0,3⟩, ⟨1,3⟩, ⟨2,3⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨3,2⟩, ⟨3,3⟩ ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem fourByFour_represents : Represents 4 4 fourByFour := by
  unfold Represents
  decide

#print axioms fourByFour_represents
end RookFour
