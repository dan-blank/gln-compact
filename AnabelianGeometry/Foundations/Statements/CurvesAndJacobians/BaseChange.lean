import Mathlib
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part01
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.QuotientHomomorphisms

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section M

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

variable (k) in
def Mor (C : Cv K Ω) (T : ThetaVarietyData K Ω) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) : Prop :=
  ∀ (V : C.CurvePlace₂) (y : T.M), π V = ZarhinThetaJacobians.cl T y → T.fl y ≤ C.ptF (k0 K k Ω) V ∧
    (∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ k0 K k Ω, σ c = c) → π (C.gp σ V) = ZarhinThetaJacobians.cl T (σ • y)) ∧
    ∀ (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂),
      s.IsSpecializationOver (k0 K k Ω) → C.IsCurveReductionAlong (k0 K k Ω) s u rd rp → π (rp V) = ZarhinThetaJacobians.cl T (T.red s y)

end M

section V

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

def Kvc (C : Cv K Ω) (T : ThetaVarietyData K Ω) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (a : T.M) (D : C.Dv) (e : T.M → C.F)
    (c : C.CurvePlace₂ → T.M → Ωˣ) : Prop :=
  ∀ (V : C.CurvePlace₂) (y b : T.M) (τ : C.F), π V = ZarhinThetaJacobians.cl T y → un C V = τ → T.ϑ (y + b) ≠ 0 →
    V.1.valuation (e b) ≤ V.1.valuation τ ^ (-D V) ∧
      C.cf V τ (D V) (e b) = (c V y : Ω) * (T.ϑ (y + a + b) / T.ϑ (y + b))

def Kv (C : Cv K Ω) (T : ThetaVarietyData K Ω) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (a : T.M) (D : C.Dv) (e : T.M → C.F) : Prop :=
  ∃ c : C.CurvePlace₂ → T.M → Ωˣ, Kvc C T π a D e c

def HasThetaPullbackDatum (C : Cv K Ω) (T : ThetaVarietyData K Ω) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (a : T.M) (D : C.Dv) : Prop :=
  ∃ e : T.M → C.F, Kv C T π a D e

end V

end PadicSections.G.Mv
