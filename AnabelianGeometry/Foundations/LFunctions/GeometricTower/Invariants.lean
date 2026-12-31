import Mathlib
import AnabelianGeometry.Foundations.LFunctions.GeometricTower.Defs
import AnabelianGeometry.Foundations.LFunctions.GeometricTower.PlaceDegree
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceLevels.FrobeniusConjugation
import AnabelianGeometry.Foundations.LFunctions.GeometricTower.Constants

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusConstantEigenvalue

open GeometricTowerFields
open scoped Matrix

theorem card_eq {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (w : ValuationSubring (HE.Cl K)) (g : HE.GK K) (hg : HE.FrobAt g w) :
    Nat.card (IsLocalRing.ResidueField (HE.below w)) =
      Nat.card ka ^ EigenvalueRatioUnit.placeDegreeLog (Nat.card ka) (HE.below w) := by
  have hQ := PlaceBelowFiniteField.card_ne_zero_of_frob w g hg
  have : Finite (IsLocalRing.ResidueField (HE.below w)) := Nat.finite_of_card_ne_zero hQ
  have hq : 1 < Nat.card ka := Finite.one_lt_card
  have hmem : ∀ c : ka, algebraMap ka K c ∈ HE.below w := by
    intro c
    have := Fintype.ofFinite ka
    refine PlaceBelowFiniteField.mem_of_pow_eq_self _ _ (Nat.card ka) hq ?_
    rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]
  let f0 : ka →+* HE.below w := (algebraMap ka K).codRestrict (HE.below w).toSubring hmem
  let f : ka →+* IsLocalRing.ResidueField (HE.below w) := (IsLocalRing.residue (HE.below w)).comp f0
  let _ : Algebra ka (IsLocalRing.ResidueField (HE.below w)) := f.toAlgebra
  have : Module.Finite ka (IsLocalRing.ResidueField (HE.below w)) := Module.Finite.of_finite
  unfold EigenvalueRatioUnit.placeDegreeLog
  rw [Module.natCard_eq_pow_finrank (K := ka) (V := IsLocalRing.ResidueField (HE.below w)),
    Nat.log_pow hq]

theorem frob_const {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
    (w : ValuationSubring (HE.Cl K)) (g : HE.GK K) (hg : HE.FrobAt g w)
    (c : HE.Cl K) (hc : c ∈ HE.kSet (K := K) p) :
    g c = c ^ Nat.card (IsLocalRing.ResidueField (HE.below w)) := by
  have hcn : c ^ Nat.card (IsLocalRing.ResidueField (HE.below w)) ∈ HE.kSet (K := K) p := by
    obtain ⟨a, ha, hca⟩ := hc
    exact ⟨a, ha, by rw [← pow_mul, mul_comm, pow_mul, hca]⟩
  have hd := FrobeniusOnConstants.sub_mem_kSet₃ p (FrobeniusOnConstants.map_mem_kSet₂ p g hc) hcn
  have hv := hg.2 c (FrobeniusOnConstants.mem_valuationSubring_of_mem_kSet p w hc)
  rw [FrobeniusOnConstants.val_lt_one_iff] at hv
  rcases hv with h | h
  · exact sub_eq_zero.mp h
  · exact absurd (FrobeniusOnConstants.mem_valuationSubring_of_mem_kSet p w (FrobeniusOnConstants.inv_mem_kSet p hd)) h


theorem cmp_symm {O E : Type} [CommRing O] [Field E] (ι : O →+* E) {n : ℕ}
    (U : Matrix.GeneralLinearGroup (Fin n) E) (Φ : (Fin n → O) ≃ₗ[O] (Fin n → O))
    (h : Cmp ι (U : Matrix (Fin n) (Fin n) E) Φ) :
    Cmp ι ((U⁻¹ : Matrix.GeneralLinearGroup (Fin n) E) : Matrix (Fin n) (Fin n) E) Φ.symm := by
  intro v
  have h1 := h (Φ.symm v)
  simp only [LinearEquiv.apply_symm_apply] at h1
  rw [h1, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]

end FrobeniusConstantEigenvalue
end G
end PadicSections

end
