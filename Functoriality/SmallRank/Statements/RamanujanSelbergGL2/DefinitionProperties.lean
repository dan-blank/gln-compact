import Functoriality.SmallRank.Statements.RamanujanSelbergGL2.Statement
open NumberField IsDedekindDomain MeasureTheory Matrix Complex
open scoped Classical
noncomputable section
namespace GT
def SanDom : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∃ (μ : Measure (Ad F)) (D : Set (Ad F)), μ.IsAddHaarMeasure ∧
    IsAddFundamentalDomain (AdeleRing.principalSubgroup (𝓞 F) F) D μ) ∧
  ∀ (μ μ' : Measure (Ad F)) [μ.IsAddHaarMeasure] [μ'.IsAddHaarMeasure] (D D' : Set (Ad F)),
    IsAddFundamentalDomain (AdeleRing.principalSubgroup (𝓞 F) F) D μ →
    IsAddFundamentalDomain (AdeleRing.principalSubgroup (𝓞 F) F) D' μ' → 0 < μ D ∧ μ D < ⊤ ∧
    ∀ f : Ad F → ℂ, Continuous f → (∀ (a : F) x, f (algebraMap F _ a + x) = f x) →
      ∫ x in D, f x ∂μ = 0 → ∫ x in D', f x ∂μ' = 0
def ExpEqRotation : Prop := ∀ θ : ℝ, (ex !![(0 : ℝ), 1; -1, 0] θ).val = !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ]
end GT
