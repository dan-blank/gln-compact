import ForMathlib.Derivation.Unramified
import ForMathlib.LinearAlgebra.Determinant.MaximalDeterminantBasis
later_mathlib

open MvPolynomial

universe u

noncomputable section

theorem RingHom.Etale.comp {A S T : Type*} [CommRing A] [CommRing S] [CommRing T]
    {f : A →+* S} {g : S →+* T} (hf : f.Etale) (hg : g.Etale) : (g.comp f).Etale := by
  rw [RingHom.etale_iff_formallyUnramified_and_smooth] at hf hg ⊢
  exact ⟨hf.1.comp hg.1, hf.2.comp hg.2⟩

namespace Algebra

variable (A : Type*) {S T ι : Type*} [CommRing A] [CommRing S] [CommRing T] [Algebra A S]
  [Algebra A T]

def IsEtaleCoordinates (u : ι → S) : Prop := (aeval u : MvPolynomial ι A →ₐ[A] S).toRingHom.Etale

variable {A}

theorem formallyEtale_aeval_of_basis [FormallySmooth A S] {y : ι → S} (b : Module.Basis ι S Ω[S⁄A])
    (hb : ∀ i, b i = KaehlerDifferential.D A S (y i)) :
    (aeval (R := A) y).toRingHom.FormallyEtale := by
  algebraize [(aeval (R := A) y).toRingHom]
  let dX := (KaehlerDifferential.mvPolynomialBasis A ι).baseChange S
  have maps_basis : KaehlerDifferential.mapBaseChange A (MvPolynomial ι A) S =
      (dX.equiv b (.refl ι)).toLinearMap := by
    refine dX.ext fun i ↦ ?_
    rw [LinearEquiv.coe_coe, dX.equiv_apply]
    simp [dX, hb, RingHom.algebraMap_toAlgebra]
  refine FormallyEtale.of_bijective_mapBaseChange (R := A) ?_
  rw [maps_basis]
  exact LinearEquiv.bijective _

theorem isEtaleCoordinates_of_basis [Finite ι] [Smooth A S] {y : ι → S}
    (b : Module.Basis ι S Ω[S⁄A]) (hb : ∀ i, b i = KaehlerDifferential.D A S (y i)) :
    IsEtaleCoordinates A y := by
  algebraize [(aeval (R := A) y).toRingHom]
  exact ⟨formallyEtale_aeval_of_basis b hb, .of_restrict_scalars_finitePresentation A _ _⟩

namespace IsEtaleCoordinates

variable {u y : ι → S} (hu : IsEtaleCoordinates A u)
include hu

theorem map {φ : S →ₐ[A] T} (hφ : φ.toRingHom.Etale) : IsEtaleCoordinates A (φ ∘ u) := by
  rw [IsEtaleCoordinates, Function.comp_def, ← comp_aeval]
  exact RingHom.Etale.comp hu hφ

theorem smooth [Finite ι] : Smooth A S := by
  algebraize [(aeval (R := A) u).toRingHom]
  have : Etale (MvPolynomial ι A) S := hu
  exact .comp A (MvPolynomial ι A) S

theorem exists_basis :
    ∃ b : Module.Basis ι S Ω[S⁄A], ∀ i, b i = KaehlerDifferential.D A S (u i) := by
  algebraize [(aeval (R := A) u).toRingHom]
  have : Etale (MvPolynomial ι A) S := hu
  refine ⟨((KaehlerDifferential.mvPolynomialBasis A ι).baseChange S).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale A (MvPolynomial ι A) S), fun i ↦ ?_⟩
  simp [RingHom.algebraMap_toAlgebra]

def basis : Module.Basis ι S Ω[S⁄A] := hu.exists_basis.choose

theorem basis_apply (i : ι) : hu.basis i = KaehlerDifferential.D A S (u i) :=
  hu.exists_basis.choose_spec i

open scoped _root_.TensorProduct in
theorem baseChange [Finite ι] (A' : Type*) [CommRing A'] [Algebra A A'] :
    IsEtaleCoordinates A' ((TensorProduct.includeRight : S →ₐ[A] A' ⊗[A] S) ∘ u) := by
  have := hu.smooth
  let := TensorProduct.rightAlgebra (R := A) (A := A') (B := S)
  refine isEtaleCoordinates_of_basis ((hu.basis.baseChange _).map
    (KaehlerDifferential.tensorKaehlerEquiv A A' S (A' ⊗[A] S))) fun i ↦ ?_
  simp [basis_apply, RingHom.algebraMap_toAlgebra]

variable {M : Type*} [AddCommGroup M] [Module A M] [Module S M] [IsScalarTower A S M]

variable [Fintype ι]

variable {N : Type*} [AddCommGroup N] [Module A N] [Module T N]
    [IsScalarTower A T N] (φ : S →ₐ[A] T)

variable [DecidableEq ι]

variable {φ}

end IsEtaleCoordinates

end Algebra
