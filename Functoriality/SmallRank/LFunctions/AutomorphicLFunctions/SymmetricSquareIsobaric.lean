import Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.QuadraticBaseChange
import Functoriality.SmallRank.AutomorphicForms.ModelComparison.CuspidalTransport
import Functoriality.SmallRank.Assembly.AutomorphicComparison.Assembly
import Functoriality.SmallRank.Assembly.AutomorphicComparison.LocalNonvanishing
import Functoriality.SmallRank.PadicGroups.WhittakerFunctionals.PrincipalSeries
open NumberField Filter Topology IsDedekindDomain
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData WeilDeligneTheory EulerProductAnalysis AutomorphicComparison
variable {X : GaloisHodgeTateData} {K : TotallyRealSubfield}
def projectionDatum {n : ℕ} (y : Fin n → ℂ) : Multiset ℂ :=
  (Finset.univ.sigma fun i : Fin n => Finset.Ici i).val.map fun p => y p.1 * y p.2
namespace AutomorphicLFunctionHypotheses
variable (A : AutomorphicLFunctionHypotheses) (lf : LocalFacts (world X)) (sh : AutomorphicComparison.LocalFactorShape (world X))
include A lf
theorem zeta (S : Finset (SymmetricPowerDeduction.Pl K)) (s : ℂ) (hs : 1 < s.re) : Summable (term (fun _ _ => 1) S s) := by
  have u : ∀ v : TotallyRealFieldFinitePlace K, Unr ((UC.one K.K).par (.inl v)) := fun v a ha => by
    rw [A.par_one, Multiset.mem_singleton] at ha
    exact ha ▸ (lf.unr_one K v).1
  convert A.G.jacquetShalikaConvergence K _ _ S (fun v _ => ⟨u v, u v⟩) s hs using 3 with v k
  have e := (congrFun (A.pairParameter_one lf (UC.one K.K)) (.inl v)).trans (A.par_one (.inl v))
  have e' : sat (pp X (UC.one K.K) (UC.one K.K) (.inl v)) = {1} := by
    rw [e, sat, Multiset.map_singleton]
    erw [(lf.unr_one K v).2]; simp
  erw [e']
  funext k; simp [DirichletSeriesPositivity.trPow]
include sh
end AutomorphicLFunctionHypotheses
end AutomorphicRepresentationsGL
