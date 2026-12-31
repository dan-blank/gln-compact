import Mathlib
import ArtinConjecture.GaloisFields.Statements.GlobalData.Existence

set_option autoImplicit false

open scoped Classical
open ArtinGalois.Data
open DworkFamily.St (Fld AbsGaloisRat Gal Qb Zb Ql cyc)
noncomputable section
namespace ArtinGalois.BNodes16

def L3 (d1 : I1) (L1 : Fld) (l3 : ℕ) : Prop := l3.Prime ∧ UnrIn L1 l3 ∧ cubeRootTwoSplittingField ≤ L1 ∧ d1.Q' ≤ L1 ∧
  (∀ g ∈ Gal d1.Q', ∀ x ∈ L1, g x ∈ L1) ∧ d1.L = L1 ⊔ sqrtF (l3 : ℚ) ∧ ArtinGalois.Data.sq (l3 : ℚ) ∉ L1

def AntiCyc : Prop := ∀ (p : ℕ) [Fact p.Prime] (a : ℚ), a < 0 → (¬ ∃ b : ℚ, b ^ 2 = a) →
  ∃ lam : AbsGaloisRat → ℚ_[p], (∀ x ∈ Gal (sqrtF a), ∀ y ∈ Gal (sqrtF a), lam (x * y) = lam x + lam y) ∧
    ContinuousOn lam (Gal (sqrtF a) : Set AbsGaloisRat) ∧ (∃ h ∈ Gal (sqrtF a), lam h ≠ 0) ∧
    ∀ c, RegularReciprocity.St.IsComplexConjugationElement c → ∀ h ∈ Gal (sqrtF a), lam (c * h * c⁻¹) = -lam h
end ArtinGalois.BNodes16
