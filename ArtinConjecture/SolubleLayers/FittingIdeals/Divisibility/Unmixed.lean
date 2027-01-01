import Mathlib
import ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
import ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.Dimension
namespace ArtinSoluble.R.Divides
open IsLocalRing Iwasawa
variable {R S A G H : Type} [CommRing R] [CommRing S] [CommRing A] [CommGroup G] [TopologicalSpace G]
  [CommGroup H] [TopologicalSpace H] {p : ℕ}

variable (R) in
def Unmixed : Prop :=
  ∀ q : Ideal R, q.IsPrime → ∀ z : R, z ≠ 0 → (∀ a ∈ q, a * z = 0) → ringKrullDim (R ⧸ q) = ringKrullDim R

theorem Unmixed.of_isDomain [IsDomain R] : Unmixed R := by
  intro q _ z hz h
  obtain rfl : q = ⊥ := eq_bot_iff.2 fun a ha => (mul_eq_zero.1 (h a ha)).resolve_right hz
  exact ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot R)

theorem Unmixed.of_free [Algebra R S] [Module.Finite R S] [Module.Free R S] [Nontrivial A] (e : A ≃+* S)
    (h : Unmixed R) : Unmixed A ∧ ringKrullDim A = ringKrullDim R := by
  let _ : Algebra R A := (e.symm.toRingHom.comp (algebraMap R S)).toAlgebra
  let e' : S ≃ₐ[R] A := AlgEquiv.ofRingEquiv (f := e.symm) fun _ => rfl
  have : Module.Finite R A := .equiv e'.toLinearEquiv
  have : Module.Free R A := .of_equiv e'.toLinearEquiv
  have hi : (algebraMap R A).IsIntegral := Algebra.IsIntegral.isIntegral
  have hd := CA.ringKrullDim_eq_of_isIntegral _ hi (FaithfulSMul.algebraMap_injective R A)
  refine ⟨fun q _ z hz hq => ?_, hd⟩
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero R hz
  rw [hd, CA.ringKrullDim_eq_of_isIntegral _ (hi.quotient (I := q)) Ideal.quotientMap_injective]
  refine h _ inferInstance _ hφ fun a ha => ?_
  rw [← smul_eq_mul, ← map_smul, Algebra.smul_def, hq _ ha, map_zero]

variable [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

variable [IsNoetherianRing A] [IsLocalRing A] [PComplete p A] [IsDomain A] [IsFiniteZpModule p G]

variable (A) in
theorem unmixed_iwasawa {n : ℕ} (e : G ≃ₜ* CommGroup.torsion G × Multiplicative (Fin n → ℤ_[p])) :
    Unmixed (Iwasawa A G) ∧ ringKrullDim (Iwasawa A G) = ringKrullDim A + n := by
  have : IsFiniteZpModule p (CommGroup.torsion G) := .subgroup _ inferInstance
  let e' : G ≃ₜ* Multiplicative (Fin n → ℤ_[p]) × CommGroup.torsion G :=
    e.trans ⟨MulEquiv.prodComm, continuous_swap, continuous_swap⟩
  have h := (Unmixed.of_isDomain (R := Iwasawa A (Multiplicative (Fin n → ℤ_[p])))).of_free
    (((pushEquiv A e').trans (prodEquiv A _ _)).toRingEquiv.trans
      (AlgEquiv.ofBijective _ toGroupRing_bijective).toRingEquiv)
  rwa [ringKrullDim_eq_of_ringEquiv (coords A (.refl (Multiplicative (Fin n → ℤ_[p])))).toRingEquiv,
    CA.ringKrullDim_mvPowerSeries, Fintype.card_fin] at h

variable [IsAdicComplete (maximalIdeal A) A]
include p

end ArtinSoluble.R.Divides
