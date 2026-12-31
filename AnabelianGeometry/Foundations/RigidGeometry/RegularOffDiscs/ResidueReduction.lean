import Mathlib
import AnabelianGeometry.Foundations.RigidGeometry.RegularOffDiscs.PivotGapReduction
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.Defs
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
def ResidueSumGivenPoints : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∀ r (X : DiscExpansionDatum M k τ r) Q, IsDiscPlaceParametrization X Q → ∀ a a', IsRegularOffDiscs X a → IsRegularOffDiscs X a' → HasFinitePolarPart X a → HasFinitePolarPart X a' →
    ∑ j, ∑ᶠ i : ℤ, (i : ℂ_[l]) * (X.e a j (-i) * X.e a' j i) = 0
def PolesAtDiscCenters : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∀ r (X : DiscExpansionDatum M k τ r) Q, IsDiscPlaceParametrization X Q →
    Function.Injective (fun j => Q j 0) ∧ ∀ a, IsRegularOffDiscs X a → HasFinitePolarPart X a →
    (∀ P : HPlace Ω F, (∀ j, P ≠ Q j 0) → a ∈ P.1) ∧ ∀ j, ∃ (c : ℤ → Ω) (N : ℕ), (∀ n, b.j (c n) = X.e a j n) ∧
      (∀ n < -(N : ℤ), c n = 0) ∧ ∀ m : ℕ, ∃ y ∈ (Q j 0).1,
        X.ta j ^ N * a - ∑ n ∈ Finset.range m, algebraMap Ω F (c ((n : ℤ) - N)) * X.ta j ^ n = X.ta j ^ m * y
end PadicSections.G.LocalCurveModels
