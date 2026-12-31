import Mathlib
import AnabelianGeometry.Foundations.AbelianVarieties.GenericPowerRoots.TwoForms
import AnabelianGeometry.Foundations.Curves.CartierProductFamily.GaloisActionForms
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaTensorBasis.BasisReduction

noncomputable section

open Classical

open scoped TensorProduct

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace ThetaTensorBasisPart01

def NormalizedThetaDataExists : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω), C₁.IsCurveModel → C₂.IsCurveModel → ∀ (Δ₁ : CoordinateDerivation₂ C₁) (Δ₂ : CoordinateDerivation₂ C₂) (π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C₁ T π₁ → Mor k C₂ T π₂ →
  ∀ U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂), Gd p h (k0 K k Ω) Δ₁ Δ₂ T π₁ π₂ U →
  ∃ (a₀ : T.M) (D₀ : C₁.Dv × C₂.Dv) (e₀₁ : T.M → C₁.F) (e₀₂ : T.M → C₂.F) (c₀₁ : C₁.CurvePlace₂ → T.M → Ωˣ)
    (c₀₂ : C₂.CurvePlace₂ → T.M → Ωˣ) (β₁ β₂ : T.M),
    T.Gen h (k0 K k Ω) a₀ ∧ Kvc C₁ T π₁ a₀ D₀.1 e₀₁ c₀₁ ∧ Kvc C₂ T π₂ a₀ D₀.2 e₀₂ c₀₂ ∧
    T.IsFixedOverSubfield (k0 K k Ω) β₁ ∧ T.IsFixedOverSubfield (k0 K k Ω) β₂ ∧ (∀ (V : C₁.CurvePlace₂) (y : T.M), ¬ C₁.IsRationalPointOver (k0 K k Ω) V → π₁ V = ZarhinThetaJacobians.cl T y → T.ϑ (y + β₁) ≠ 0) ∧ (∀ (V : C₂.CurvePlace₂) (y : T.M), ¬ C₂.IsRationalPointOver (k0 K k Ω) V → π₂ V = ZarhinThetaJacobians.cl T y → T.ϑ (y + β₂) ≠ 0) ∧
    (∃ (V : C₁.CurvePlace₂) (y : T.M), C₁.IsRationalPointOver (k0 K k Ω) V ∧ π₁ V = ZarhinThetaJacobians.cl T y ∧ T.IsFixedOverSubfield (k0 K k Ω) y ∧ T.ϑ (y + β₁) ≠ 0) ∧ (∃ (V : C₂.CurvePlace₂) (y : T.M), C₂.IsRationalPointOver (k0 K k Ω) V ∧ π₂ V = ZarhinThetaJacobians.cl T y ∧ T.IsFixedOverSubfield (k0 K k Ω) y ∧ T.ϑ (y + β₂) ≠ 0) ∧ e₀₁ β₁ = 1 ∧ e₀₂ β₂ = 1 ∧
    ∃ (R J : ℕ) (b₁ b₂ : Fin R → T.M) (r₁ : Fin R → C₁.F) (r₂ : Fin R → C₂.F) (ρ : Fin J → Fin R → Ω),
      (∀ i, T.IsFixedOverSubfield (k0 K k Ω) (b₁ i) ∧ T.IsFixedOverSubfield (k0 K k Ω) (b₂ i)) ∧
      (∀ i, r₁ i ∈ C₁.FunctionSubfieldOver (k0 K k Ω) ∧ r₂ i ∈ C₂.FunctionSubfieldOver (k0 K k Ω)) ∧
      (∀ i, (∀ (V : C₁.CurvePlace₂) (y : T.M), ¬ C₁.IsRationalPointOver (k0 K k Ω) V → π₁ V = ZarhinThetaJacobians.cl T y → T.ϑ (y + b₁ i) ≠ 0)) ∧ (∀ i, (∀ (V : C₂.CurvePlace₂) (y : T.M), ¬ C₂.IsRationalPointOver (k0 K k Ω) V → π₂ V = ZarhinThetaJacobians.cl T y → T.ϑ (y + b₂ i) ≠ 0)) ∧
      (∀ j i, ρ j i ∈ SectionRatioField₂ (k0 K k Ω) T a₀) ∧ J = Module.finrank Ω (U a₀ D₀) ∧
      ∀ t ∈ U a₀ D₀, t ∈ Submodule.span Ω (Set.range fun j : Fin J =>
        ∑ i, ρ j i • ((r₁ i * ThetaBasisStatements.Eps C₁ T a₀ e₀₁ β₁ 0 (b₁ i)) ⊗ₜ[Ω]
          (r₂ i * ThetaBasisStatements.Eps C₂ T a₀ e₀₂ β₂ 0 (b₂ i))))

end ThetaTensorBasisPart01

end PadicSections.G.Mv
