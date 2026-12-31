import Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.SymmetricSquareIsobaric
open NumberField Filter Topology IsDedekindDomain Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData EulerProductAnalysis AutomorphicComparison
theorem sat_sum {l : SymmetricPowerDeduction.Loc} {ι : Type} (I : Finset ι) (f : ι → l.Par) :
    sat (∑ i ∈ I, f i) = ∑ i ∈ I, sat (f i) := by
  induction I using Finset.induction_on <;> simp [*]
variable {X : GaloisHodgeTateData} {K : TotallyRealSubfield} {n : ℕ} {b : ℝ}
end AutomorphicRepresentationsGL
