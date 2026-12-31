import Mathlib
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part07
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.TensorFunctionFields
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part10

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def CurvePairFirstProperty : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π →
  ∀ (a : T.M) (D : C.Dv), T.Gen h (k0 K k Ω) a → HasThetaPullbackDatum C T π a D → ∀ e : ℕ,
    ∃ (n : ℕ) (f : T.M → Ω), f ∈ T.Sec (k0 K k Ω) n 0 ∧ 2 ≤ n ∧ f ≠ 0 ∧
      ∀ (τ : T.M) (D' : C.Dv), f τ ≠ 0 → HasThetaPullbackDatum C T π τ D' →
        Module.finrank Ω (Submodule.span Ω ((Δ.CartierOperator p)^[e] '' (Δ.FormsWithBoundedPoles (p ^ e • D') : Set C.F))) =
          Module.finrank Ω (Submodule.span Ω ((Δ.CartierOperator p)^[e] '' (Δ.FormsWithBoundedPoles (p ^ e • D) : Set C.F)))

def CurvePairFourthProperty : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h → ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π →
  ∀ (m : ℕ) (P : C.CurvePlace₂) (x a : T.M) (D : C.Dv), ¬ p ∣ m → C.IsGenericPointOver (k0 K k Ω) P →
    π P = ZarhinThetaJacobians.cl T (m • x) → a ∈ T.TorsionPreimageSubgroup m → HasThetaPullbackDatum C T π a D →
    (D ∈ B.Prin Ω C.F ↔ ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ C.ptF (k0 K k Ω) P, σ c = c) →
      T.ee m (σ • x - x) a = 1)


end PadicSections.G.Mv
