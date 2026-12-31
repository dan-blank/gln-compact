import Mathlib
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part11
import AnabelianGeometry.Foundations.Curves.DiagonalCentre.KummerFunctionNumerator
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaDivisorClass.ReductionToDegree
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.AdditivityInPoint
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.TrivialDivisorMain

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def KummerValueFixed : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π →
  ∀ (m : ℕ) (P : C.CurvePlace₂) (x a : T.M), 2 ≤ m → ¬ p ∣ m → C.IsGenericPointOver (k0 K k Ω) P →
    π P = ZarhinThetaJacobians.cl T (m • x) → a ∈ T.TorsionPreimageSubgroup m → T.IsFixedOverSubfield (k0 K k Ω) a → HasThetaPullbackDatum C T π a 0 →
    ∃ b : T.M, T.IsFixedOverSubfield (k0 K k Ω) b ∧ KummerFunctionDenominator T m b x ≠ 0 ∧ KummerFunctionNumerator T m a b x ≠ 0 ∧
      ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ C.ptF (k0 K k Ω) P, σ c = c) →
        σ (KummerFunctionNumerator T m a b x / KummerFunctionDenominator T m b x) = KummerFunctionNumerator T m a b x / KummerFunctionDenominator T m b x

theorem kc_add_of_mem_lattice {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {C : Cv K Ω} (hC : C.IsCurveModel) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
    {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hπ : Mor k C T π) {a y : T.M} {D : C.Dv}
    (hK : HasThetaPullbackDatum C T π a D) (hy : y ∈ T.Λ) : HasThetaPullbackDatum C T π (a + y) D := by
  have hKtc : Ktc := thetaPullback_add_of_finite_of_ratio
    (thetaZeroPlacesFinite_of_hypotheses (placeDivisorEleventhStatement_of jR_holds) jR_holds genericValuesStatement_holds Products₂.s0a Products₂.s0b JacobianConstruction.j8L)
    (thetaRatioIsValue_of_hypotheses₂ (placeDivisorEleventhStatement_of jR_holds) jR_holds genericValuesStatement_holds Products₂.s0a Products₂.s0b JacobianConstruction.j8L)
  obtain ⟨e, c, hc⟩ := hK
  obtain ⟨e', c', hc'⟩ := thetaPullback_const p K k Ω hp hU C hC h T hT π hπ y (Or.inl hy)
  obtain ⟨e'', h''⟩ := hKtc p K k Ω hp hU C hC h T hT π hπ a y D 0 e e' c c' hc hc'
  rw [add_zero] at h''
  exact ⟨e'', c * c', h''⟩

end PadicSections.G.Mv
