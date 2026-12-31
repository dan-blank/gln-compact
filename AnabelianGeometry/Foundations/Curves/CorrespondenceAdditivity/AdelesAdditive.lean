import Mathlib
import AnabelianGeometry.Foundations.Curves.CorrespondenceAdditivity.AdmissiblePairingDifference
import AnabelianGeometry.Foundations.Curves.AdeleCorrespondence.ThirdClause

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem adeleCorrespondence_add (hDe : DerivationStatementTwo) (hCa : CartierOperatorStatement) (hLeR : LocalEquationAuxiliaryC) {p : ℕ} {K k Ω : Type} [Field K] [Field k]
    [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) {C' : Cv K Ω} (hC' : C'.IsCurveModel)
    (Δ' : CoordinateDerivation₂ C') (P : C'.CurvePlace₂) (hPg : C'.IsGenericPointOver (k0 K k Ω) P) (X X' : C.Dv) (ξ : C.CurvePlace₂ →₀ C.F)
    (ζ ζ' : C'.CurvePlace₂ →₀ C'.F) (hX : IsPointFieldDegreeZeroDivisor k C P X) (hX' : IsPointFieldDegreeZeroDivisor k C P X') (hξ : IsRationalRepartition k C ξ)
    (hζ : PhR k p Δ Δ' P X ξ ζ) (hζ' : PhR k p Δ Δ' P X' ξ ζ') :
    PhR k p Δ Δ' P (X + X') ξ (ζ + ζ') := by
  have hE : k0 K k Ω ≤ C'.ptF (k0 K k Ω) P := fun a ha =>
    IntermediateField.subset_adjoin _ _ (Or.inl ha)
  have hreg : ∀ f ∈ C'.FunctionSubfieldOver (k0 K k Ω), f ∈ P.1 :=
    ((genericValuesStatement_holds p K k Ω hp hU C' hC' (k0 K k Ω)).2 P).1.1 hPg
  obtain ⟨hz1, hz2, hz3⟩ := hζ
  obtain ⟨hz1', hz2', hz3'⟩ := hζ'
  refine ⟨fun U => ?_, fun U hU => ?_, ?_⟩
  · rw [Finsupp.add_apply]; exact add_mem (hz1 U) (hz1' U)
  · rcases Finset.mem_union.1 (Finsupp.support_add hU) with h | h
    · exact hz2 U h
    · exact hz2' U h
  intro s u rd rp u' rd' rp' hs hR hR' f Df Y hf hDf hsupp
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  obtain ⟨f₁, D₁, hf₁, hD₁, hs₁⟩ := exists_admissible_function hLeR hp hU hC s u rd rp hs hR _ hE X hX.1 ξ
  obtain ⟨f₂, D₂, hf₂, hD₂, hs₂⟩ := exists_admissible_function hLeR hp hU hC s u rd rp hs hR _ hE X' hX'.1 ξ
  have h₁ := hz3 s u rd rp u' rd' rp' hs hR hR' f₁ D₁ 0 hf₁ hD₁ hs₁
  have h₂ := hz3' s u rd rp u' rd' rp' hs hR hR' f₂ D₂ 0 hf₂ hD₂ hs₂
  have hD12 : B.IsDivOf Ω C.F (f₁ * f₂) (D₁ + D₂) := fun V t ht => by
    rw [map_mul, hD₁ V t ht, hD₂ V t ht, Finsupp.add_apply, zpow_add₀ (B.Voc_unif_ne_zero V ht)]
  have hs12 : ∀ x ∈ (X + X' + (D₁ + D₂) - p • (0 : C.Dv)).support, rp x ∉ ξ.support := by
    intro x hx hxξ
    have e1 : (X + D₁ - p • (0 : C.Dv)) x = 0 := by
      by_contra h0; exact hs₁ x (Finsupp.mem_support_iff.2 h0) hxξ
    have e2 : (X' + D₂ - p • (0 : C.Dv)) x = 0 := by
      by_contra h0; exact hs₂ x (Finsupp.mem_support_iff.2 h0) hxξ
    apply Finsupp.mem_support_iff.1 hx
    simp only [smul_zero, sub_zero, Finsupp.add_apply] at e1 e2 ⊢
    linarith
  have h₀ := pairing_dlog_sub_pairing_dlog_mem_of_admissible hDe hCa hp hU hC Δ (X + X') ξ hξ s u rd rp hs hR f (f₁ * f₂) Df
    (D₁ + D₂) Y 0 hf (mul_ne_zero hf₁ hf₂) hDf hD12 hsupp hs12
  rw [coordinateLogDeriv_mul Δ hf₁ hf₂, adelePairing_add_right hp hU hC Δ] at h₀
  rw [Finsupp.add_apply, PlaceValueLinearity.value_add₂ C' hC'.1 P _ _ (hreg _ (hz1 _)) (hreg _ (hz1' _))]
  have := add_mem (add_mem h₀ h₁) h₂
  convert this using 1
  ring


end PadicSections.G.Mv
