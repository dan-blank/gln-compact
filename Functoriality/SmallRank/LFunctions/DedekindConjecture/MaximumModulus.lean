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
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture.goods
open AdelicSymplecticBasics (Pl Fv toV)
open ArtinSatoTate.FormalEulerProduct (ph gw ph_ne_zero_and_count_normalizedFactors primeIdealProd_injective exists_primeIdealProd_eq hI hI_summable zeta_eq idealTerm_primeIdealProd hasSum_S)
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {n : ℕ}

def Good (T : Finset (Pl K)) (𝔞 : Ideal (𝓞 K)) : Prop := 𝔞 ≠ ⊥ ∧ ∀ w ∈ T, ¬ 𝔞 ≤ w.asIdeal

theorem finite_places_above₄ (S : Finset (Pl F)) :
    {w : Pl K | ∃ v ∈ S, w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 K)) = v.asIdeal}.Finite := by
  have hP : (∏ v ∈ S, v.asIdeal) ≠ ⊥ := Finset.prod_ne_zero_iff.2 fun v _ => v.ne_bot
  have hI : Ideal.map (algebraMap (𝓞 F) (𝓞 K)) (∏ v ∈ S, v.asIdeal) ≠ 0 := fun h =>
    hP ((Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 K))).1 h)
  refine (Ideal.finite_factors hI).subset ?_
  rintro w ⟨v, hv, e⟩
  refine Ideal.dvd_iff_le.2 (Ideal.map_le_iff_le_comap.2 ?_)
  rw [e]
  exact Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ hv)

def TS (K : Type) [Field K] [NumberField K] [Algebra F K] (S : Finset (Pl F)) : Finset (Pl K) := (finite_places_above₄ S).toFinset

end DedekindConjecture.goods
end
end
section
open NumberField Matrix MeasureTheory Complex
open scoped ComplexConjugate InnerProductSpace
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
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
