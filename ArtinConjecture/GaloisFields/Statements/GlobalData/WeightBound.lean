import Mathlib
import ArtinConjecture.GaloisFields.Statements.Rigidity.ConditionalHypotheses

set_option autoImplicit false

open scoped Classical NumberField
open ArtinGalois.Data ArtinGalois.BNodes ArtinGalois.BNodes3
open ArtinSoluble.Main (Cond)
noncomputable section
namespace ArtinGalois.BNodes10

def WeightLowerBound (k0 : ℕ → ℕ) : Cond := fun p _ _ _ _ d4 _ _ _ _ => k0 p ≤ d4.κ
def ConditionConjunction (C C' : Cond) : Cond := fun p _ d1 d2 d3 d4 d5 d6 d7 d8 =>
  C p d1 d2 d3 d4 d5 d6 d7 d8 ∧ C' p d1 d2 d3 d4 d5 d6 d7 d8
def ExistenceForLargeWeight (k0 : ℕ → ℕ) (C : Cond) : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3)
  (d5 : I5 d4), k0 p ≤ d4.κ → ∃ d6 : I6 d5, ∀ d7 : I7 d6, ∃ d8 : I8 d7, C _ _ _ _ _ _ _ _ d8
end ArtinGalois.BNodes10
