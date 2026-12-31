import Mathlib
import AnabelianGeometry.Foundations.Curves.AutomorphismAction.PushforwardDimension
import AnabelianGeometry.Foundations.Curves.ConverseTheorem.Part01
import AnabelianGeometry.Foundations.Curves.CartierStableForms.Statements
import AnabelianGeometry.Foundations.AbelianVarieties.GenericPowerRoots.Part05
import AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.GenericPoint
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part05

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section S

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem hasThetaPullbackDatum_of_nsmul_morphism (hKta : Kta) (hKtb : Ktb) (hKtc : Ktc) (hKtd : Ktd) (hKtf : Ktf) (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
    {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hπ : Mor k C T π) (n : ℕ) (hn : 1 ≤ n) {a' : T.M} {D' : C.Dv}
    (hK : HasThetaPullbackDatum C T (fun V => n • π V) a' D') : HasThetaPullbackDatum C T π (n • a') D' := by
  obtain ⟨D₁, -, e₁, hv₁, -⟩ := hKta p K k Ω hp hU C hC h T hT π hπ (n • a')
  have hK₁ : HasThetaPullbackDatum C T π (n • a') D₁ := ⟨e₁, hv₁⟩
  have hK₂ : HasThetaPullbackDatum C T (fun V => n • π V) a' D₁ :=
    divisorClassAlongMultiple_of_parts hKta hKtb hKtc hKtd hKtf p K k Ω hp hU C hC h T hT π hπ n (n • a') a' D₁ hn hK₁
      (by rw [sub_self]; exact T.Λ.zero_mem)
  have hmor := morphismAlongMultiple_holds p K k Ω hp hU C hC h T hT π hπ n
  have hP := ((hKtb p K k Ω hp hU C hC h T hT _ hmor a' D₁ hK₂).2 D').1 hK
  exact ((hKtb p K k Ω hp hU C hC h T hT π hπ (n • a') D₁ hK₁).2 D').2 hP

end S

end PadicSections.G.Mv
