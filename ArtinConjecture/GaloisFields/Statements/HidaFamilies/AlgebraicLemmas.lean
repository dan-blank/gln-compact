import Mathlib
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGalois.BlockPermutationLemmas

section F52
variable {B : Type} [CommRing B] {N : ℕ}
def Phi (m : ℕ) : MvPolynomial (Fin N ⊕ Fin N) B :=
  ∏ a : Fin N, ∏ a' : Fin N, if ((a : ℕ) < m) ≠ ((a' : ℕ) < m) then
    (MvPolynomial.X (Sum.inl a) - MvPolynomial.X (Sum.inr a')) else 1
def BlockPermutationGroup (N m : ℕ) : Subgroup (Equiv.Perm (Fin N)) where
  carrier := {σ | ∀ a, ((σ a : ℕ) < m) ↔ ((a : ℕ) < m)}
  one_mem' a := Iff.rfl
  mul_mem' {σ τ} hσ hτ a := (hσ (τ a)).trans (hτ a)
  inv_mem' {σ} hσ a := by
    have h := hσ (σ⁻¹ a)
    simp only [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at h
    exact h.symm
structure ExtendedAffineWeylModule (B : Type) [CommRing B] (N : ℕ) where
  M : Type
  [addCommGroup₂ : AddCommGroup M]
  [modA : Module (MvPolynomial (Fin N) B) M]
  s : Equiv.Perm (Fin N) →* AddMonoid.End M
  comm : ∀ σ (P : MvPolynomial (Fin N) B) x, s σ (P • x) = MvPolynomial.rename σ P • s σ x
attribute [instance] ExtendedAffineWeylModule.addCommGroup₂ ExtendedAffineWeylModule.modA
def ExistsInvariantDecomposition : Prop := ∀ (B : Type) [CommRing B] (N m : ℕ), ∃ (k : ℕ) (f g : Fin k → MvPolynomial (Fin N) B),
  (∀ j, ∀ σ ∈ BlockPermutationGroup N m, MvPolynomial.rename σ (f j) = f j ∧ MvPolynomial.rename σ (g j) = g j) ∧
  (∑ j, MvPolynomial.rename Sum.inl (f j) * MvPolynomial.rename Sum.inr (g j)) = Phi (B := B) (N := N) m
end F52

end ArtinGalois.BlockPermutationLemmas
