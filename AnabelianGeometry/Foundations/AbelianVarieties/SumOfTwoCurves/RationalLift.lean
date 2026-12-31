import Mathlib
import AnabelianGeometry.Foundations.AbelianVarieties.SumOfTwoCurves.GenericOverAlgebraicExtension
import AnabelianGeometry.Foundations.AbelianVarieties.SumOfTwoCurves.TranscendentalExchange
import AnabelianGeometry.Foundations.Curves.GenericValues.Main
import AnabelianGeometry.Foundations.Curves.GenericValues.PrescribedValue
import AnabelianGeometry.Foundations.AbelianVarieties.CubicThetaCoordinates.PointFieldFinitelyGenerated
import AnabelianGeometry.Foundations.FieldTheory.LinearDisjointness.Main02

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section E

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω]

theorem RationalPointLift.gpT (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    (L : IntermediateField K Ω) (P : C.CurvePlace₂) {t : C.F} (ht0 : t ∈ C.F₀)
    (htc : t ∉ Set.range (algebraMap Ω C.F)) (htP : t ∈ P.1) :
    C.IsGenericPointOver L P ↔ Transcendental L (C.vl P t) :=
  (((genericValuesStatement_holds p K k Ω hp hU C hC L).2 P).2.2.2 t (Subfield.subset_closure (Or.inl ht0)) htP htc).1

theorem RationalPointLift.base_function_mem_generic_place (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    {L : IntermediateField K Ω} {P : C.CurvePlace₂} (hG : C.IsGenericPointOver L P) {t : C.F} (ht0 : t ∈ C.F₀) : t ∈ P.1 :=
  (((genericValuesStatement_holds p K k Ω hp hU C hC L).2 P).1.mp hG) t (Subfield.subset_closure (Or.inl ht0))

theorem RationalPointLift.value_mem_pointField₂ {C : Cv K Ω} (L : IntermediateField K Ω) (P : C.CurvePlace₂) {t : C.F}
    (ht0 : t ∈ C.F₀) (htP : t ∈ P.1) : C.vl P t ∈ C.ptF L P :=
  IntermediateField.subset_adjoin K _ (Or.inr ⟨t, Subfield.subset_closure (Or.inl ht0), htP, rfl⟩)

theorem RationalPointLift.generic_over_closures_of_pair_swap (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    {P₁ P₂ : C.CurvePlace₂} (hG : G2 C C (k0 K k Ω) P₁ P₂) : GenericOverAlgebraicExtension.IsGenericOverClosures C (k0 K k Ω) P₂ P₁ := by
  intro L hL hle halg
  obtain ⟨t, ht0, htc⟩ := Cv.exists_nonconstant_of_Md0 C hC
  have hk2 : k0 K k Ω ≤ C.ptF (k0 K k Ω) P₂ := le_pointField₄ C _ P₂
  have hG1 : C.IsGenericPointOver (k0 K k Ω) P₁ := generic_place_anti C hk2 P₁ hG.2
  have ht1 : t ∈ P₁.1 := RationalPointLift.base_function_mem_generic_place hp hU hC hG1 ht0
  have hy : Transcendental (C.ptF (k0 K k Ω) P₂) (C.vl P₁ t) :=
    (RationalPointLift.gpT hp hU hC _ P₁ ht0 htc ht1).mp hG.2
  exact (RationalPointLift.gpT hp hU hC L P₁ ht0 htc ht1).mpr (AlgebraicTranscendentalTransfer.transc_up hle halg hy)

theorem RationalPointLift.pointField_le_of_not_generic (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) (hk : k0 K k Ω ≤ L) {V : C.CurvePlace₂} (hng : ¬ C.IsGenericPointOver L V) :
    C.ptF (k0 K k Ω) V ≤ L := by
  intro a ha
  have h1 := ((genericValuesStatement_holds p K k Ω hp hU C hC L).2 V).2.2.1 hng a (pointField_mono₂ C hk V ha)
  exact AlgebraicTranscendentalTransfer.mem_of_alg L hL.1 h1

theorem RationalPointLift.lift {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {C : Cv K Ω}
    {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hM : Mor k C T π) {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) {V : C.CurvePlace₂}
    (hle : C.ptF (k0 K k Ω) V ≤ L) : ∃ y, π V = ZarhinThetaJacobians.cl T y ∧ T.IsFixedOverSubfield L y := by
  obtain ⟨y₀, hy₀⟩ := QuotientAddGroup.mk_surjective (π V)
  have hfl : T.fl y₀ ≤ L := ((hM V y₀ hy₀.symm).1).trans hle
  obtain ⟨l, hl, hFx⟩ := hT.o6b L hL y₀ hfl
  refine ⟨y₀ + l, ?_, hFx⟩
  rw [← hy₀]
  refine (QuotientAddGroup.eq (s := T.Λ)).mpr ?_
  have e : -y₀ + (y₀ + l) = l := by abel
  rw [e]; exact hl

end E

end PadicSections.G.Mv
