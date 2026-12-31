import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.GaloisActionOnJacobian

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def BasedTranslateIsMorphism : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π →
    Mor k C T (fun V => π V - π C.inf)

end PadicSections.G.Mv
