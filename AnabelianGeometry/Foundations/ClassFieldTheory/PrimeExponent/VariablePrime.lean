import Mathlib
import AnabelianGeometry.Foundations.ClassFieldTheory.PrimeExponent.FreeGroupRelations
import AnabelianGeometry.Foundations.Algebra.PowerSeriesCharts.FractionFieldCoefficients
import AnabelianGeometry.Foundations.AutomorphicForms.ModularFunctions.ThetaSeries
import AnabelianGeometry.Foundations.AutomorphicForms.ProModularity.Part03

set_option linter.unusedVariables false

noncomputable section

namespace PadicSections
namespace G
namespace PrimeExponentGaloisCohomology

open Classical Finset NumberField
open IsLocalRing Polynomial
open scoped NNReal
open MarkedProTwoPresentation (PS up)
open HilbertQuasimodularForms (T BoundedQuasimodularSeries emb nn IntegerNormOfAlgebraicInteger Tr)

variable (l : ℕ) [Fact l.Prime]

def Og : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], IsCompleteUnramifiedBase l O → ∀ (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] [Module.Finite O O'] [CharZero O'] (P : ℕ) (L : Submodule O (Fin P → O')) (t : Fin P → L) (n ℓ : ℕ),
  Module.length O (L ⧸ (Submodule.pi Set.univ
      (fun _ : Fin P => (Ideal.span {(l : O') ^ (2 * n + 1)}).restrictScalars O)).comap L.subtype) ≤
    ((ℓ * n : ℕ) : ℕ∞) → 1 ≤ n →
  (l : O') ^ (n * (P - ℓ)) ∣ (Matrix.of fun i j => ((t j : Fin P → O') i)).det

def HasCoefficientGrowthBound (O : Type) [CommRing O] {σ : Type} (h n : ℕ) (f : PS σ (FractionRing O)) : Prop :=
  ∀ m : σ →₀ ℕ, ∃ c : O, (MvPowerSeries.coeff m f) ^ h * (l : FractionRing O) ^ m.degree =
    (l : FractionRing O) ^ n * algebraMap O (FractionRing O) c

def PolynomialLimitSeries (O σ : Type) [CommRing O] (h : ℕ) : Set (PS σ (FractionRing O)) :=
  {f | HasCoefficientGrowthBound l O h 0 f ∧ ∀ n, ∃ p : MvPolynomial σ (FractionRing O), HasCoefficientGrowthBound l O h n (f - (p : PS σ (FractionRing O)))}

def Lw : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], IsCompleteUnramifiedBase l O →
  ∀ (σ : Type) [Fintype σ] (h : ℕ), 1 ≤ h → ∀ (a b : PS σ O) (M : (PS σ O)[X]) (κ N : ℕ),
    M.Monic → 1 ≤ M.natDegree → HasCoefficientGrowthBound l O h κ (up O σ a) → ¬ HasCoefficientGrowthBound l O h (κ + 1) (up O σ a) →
    HasCoefficientGrowthBound l O h (M.natDegree * κ * (N + 1)) (up O σ ((M.scaleRoots a).eval b)) →
    ∃ r ∈ PolynomialLimitSeries l O σ h, HasCoefficientGrowthBound l O h (κ + N) (up O σ b - up O σ a * r)

end PrimeExponentGaloisCohomology
end G
end PadicSections
