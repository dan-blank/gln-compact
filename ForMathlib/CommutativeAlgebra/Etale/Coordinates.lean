import ForMathlib.CommutativeAlgebra.Etale.TranscendenceDegree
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

open _root_.TensorProduct Algebra Algebra.TensorProduct in
theorem Algebra.TensorProduct.ker_includeRight {S B T : Type*} [CommRing S] [CommRing B]
    [CommRing T] [Algebra S B] [Algebra S T] (surjective : Function.Surjective (ofId S B)) :
    RingHom.ker (includeRight : T →ₐ[S] B ⊗[S] T) =
      (RingHom.ker (algebraMap S B)).map (algebraMap S T) := by
  let e := (Algebra.TensorProduct.lid S T).toRingEquiv
  calc _ = (RingHom.ker (map (ofId S B) (.id S T))).comap e.symm := Ideal.ext (by simp [e])
    _ = _ := by
      rw [rTensor_ker _ surjective, Ideal.comap_symm]
      exact (Ideal.map_map ..).trans (congrArg₂ _ (by ext; simp [Algebra.smul_def]) rfl)

open _root_.TensorProduct Algebra.TensorProduct in
theorem AlgHom.exists_etale_of_surjective {A S B T C : Type*} [CommRing A] [CommRing S] [CommRing B]
    [CommRing T] [CommRing C] [Algebra A S] [Algebra A B] [Algebra A T] [Algebra A C]
    {φ : S →ₐ[A] T} (hφ : φ.toRingHom.Etale) {π : S →ₐ[A] B} (surjective : Function.Surjective π)
    {ψ : T →ₐ[A] C} (onto : Function.Surjective ψ)
    (ker_eq : RingHom.ker ψ = (RingHom.ker π).map φ) :
    ∃ χ : B →ₐ[A] C, χ.toRingHom.Etale ∧ ∀ s, χ (π s) = ψ (φ s) := by
  algebraize [π.toRingHom, φ.toRingHom]
  let ν : T →ₐ[A] B ⊗[S] T := includeRight.restrictScalars A
  have ν_onto : Function.Surjective ν := includeRight_surjective T surjective
  have ker_ν : RingHom.ker ν = RingHom.ker ψ := (ker_includeRight surjective).trans ker_eq.symm
  let e : B ⊗[S] T ≃ₐ[A] C := (Ideal.quotientKerAlgEquivOfSurjective ν_onto).symm.trans
    ((Ideal.quotientEquivAlgOfEq A ker_ν).trans (Ideal.quotientKerAlgEquivOfSurjective onto))
  have value (t) : e (ν t) = ψ t := by simp [e]
  exact ⟨e.toAlgHom.comp (IsScalarTower.toAlgHom A B _),
    (RingHom.etale_algebraMap.2 inferInstance).comp (.of_bijective e.bijective),
    fun s ↦ (congrArg e (includeRight.commutes s).symm).trans (value _)⟩

theorem MvPolynomial.ker_killCompl {R ι κ : Type*} [CommRing R] {e : κ → ι}
    (he : Function.Injective e) :
    RingHom.ker (killCompl (R := R) he) = Ideal.span (X '' (Set.range e)ᶜ) := by
  ext p
  calc killCompl he p = 0 ↔ ∀ m ∈ Set.range (Finsupp.mapDomain e), p.coeff m = 0 := by
        simp [MvPolynomial.ext_iff, coeff_killCompl]
    _ ↔ _ := by
      simp only [Finsupp.mem_range_mapDomain_iff e he, mem_ideal_span_X_image, mem_support_iff]
      exact forall_congr' fun m ↦ by simp [-Set.mem_range]; rw [not_imp_comm]; simp [-Set.mem_range]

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

theorem restrictScalars (A₀ : Type*) [CommRing A₀] [Algebra A₀ A] [Algebra A₀ S]
    [IsScalarTower A₀ A S] [Etale A₀ A] : IsEtaleCoordinates A₀ u := by
  let : Algebra (MvPolynomial ι A₀) (MvPolynomial ι A) := algebraMvPolynomial
  have etale : (algebraMap (MvPolynomial ι A₀) (MvPolynomial ι A)).Etale :=
    RingHom.etale_algebraMap.2 (.of_equiv (IsPushout.equiv A₀ (MvPolynomial ι A₀) A _))
  have factors :
      (aeval (R := A₀) u).toRingHom = (aeval (R := A) u).toRingHom.comp (algebraMap _ _) :=
    RingHom.ext fun p ↦ (aeval_map_algebraMap A u p).symm
  rw [IsEtaleCoordinates, factors]
  exact etale.comp hu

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

section Zero

variable {π : S →ₐ[A] T} (surjective : Function.Surjective π)
include surjective

theorem of_surjective {κ : Type*} {e : κ → ι} (he : Function.Injective e)
    (ker_eq : RingHom.ker π = Ideal.span (u '' (Set.range e)ᶜ)) :
      IsEtaleCoordinates A (π ∘ u ∘ e) := by
  obtain ⟨ψ, etale, ψ_apply⟩ := AlgHom.exists_etale_of_surjective hu
    (Function.LeftInverse.surjective (killCompl_rename_app he)) surjective
    (by simp [ker_eq, ker_killCompl, Ideal.map_span, Set.image_image])
  have ψ_X (j : κ) : ψ (X j) = π (u (e j)) := by simpa [killCompl] using ψ_apply (X (e j))
  rwa [aeval_unique ψ, Function.comp_def, funext ψ_X] at etale

end Zero

variable {M : Type*} [AddCommGroup M] [Module A M] [Module S M] [IsScalarTower A S M]

variable [Fintype ι]

variable {N : Type*} [AddCommGroup N] [Module A N] [Module T N]
    [IsScalarTower A T N] (φ : S →ₐ[A] T)

variable [DecidableEq ι]

variable {φ}

end IsEtaleCoordinates

end Algebra
