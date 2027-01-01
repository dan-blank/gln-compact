import Mathlib
import Functoriality.SmallRank.LFunctions.DedekindConjecture.LocalStatements
import Functoriality.SmallRank.LFunctions.ArtinConjecture.FormalEulerProduct
import Functoriality.SmallRank.Adeles.GeneralLinearGroup.Basic
import Functoriality.SmallRank.RealGroups.Capelli.KFiniteVectors
import Functoriality.SmallRank.RealGroups.LanglandsClassification.Statement
import Functoriality.SmallRank.AutomorphicForms.LocalComponents.RealStandardModules
import Functoriality.SmallRank.RealGroups.Capelli.IntegrationByParts
import Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Functoriality.SmallRank.LFunctions.RankinSelberg.Seminorms
section
open NumberField Matrix IsDedekindDomain
open scoped Classical nonZeroDivisors
noncomputable section
namespace DedekindConjecture.goods
open AdelicSymplecticBasics (Pl Fv toV)
open ArtinSatoTate.FormalEulerProduct (ph gw ph_ne_zero_and_count_normalizedFactors primeIdealProd_injective exists_primeIdealProd_eq hI hI_summable zeta_eq idealTerm_primeIdealProd hasSum_S)
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {n : ℕ}

def Good (T : Finset (Pl K)) (𝔞 : Ideal (𝓞 K)) : Prop := 𝔞 ≠ ⊥ ∧ ∀ w ∈ T, ¬ 𝔞 ≤ w.asIdeal

end DedekindConjecture.goods
end
end
section
open NumberField Matrix MeasureTheory Complex
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace DedekindConjecture.caps
open RamanujanSelberg RamanujanSelberg.SquareIntegrableTranslateSpan
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open SymplecticTransfer (rt)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {μ : Measure (G1 K (Fin n))} {D : Set (G1 K (Fin n))}
  {W : Submodule ℂ (GK K n → ℂ)} {s : ℂ} {τ : (GK K n → ℂ) →ₗ[ℂ] Lp ℂ 2 (nu μ D)} [μ.IsHaarMeasure]
  {Z : Type} [TopologicalSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]
variable (μ D s) in
def WW : Submodule ℂ (GK K n → ℂ) := ⨅ x, (Gd μ D s).comap (SymplecticTransfer.rtL x)
end DedekindConjecture.caps
end
end
