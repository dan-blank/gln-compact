import Functoriality.SmallRank.LFunctions.Unfolding.AbstractUnfolding
import Functoriality.SmallRank.AutomorphicForms.ThetaSeries.AdelicCover
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.UnipotentHaarMeasure
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.E6
open AdelicSymplecticBasics AbstractUnfolding AdelicThetaCover
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
theorem mem_semilocalUnipotent_iff_mem_radical {g : SAdicSymplecticGroup F S0 n} : g ∈ SemilocalUnipotent S0 n ↔ ((g, 1) : GA F S0 n) ∈ adelicUnipotentRadicalSp S0 (wtB n) := by
  have : SemilocalUnipotent S0 n = (adelicUnipotentRadicalSp S0 (wtB n)).comap (MonoidHom.inl (SAdicSymplecticGroup F S0 n) (FiniteAdelicSymplecticGroup F S0 n)) :=
    le_antisymm ((Subgroup.closure_le _).2 fun _ h => Subgroup.mem_comap.2 h)
      fun _ h => Subgroup.subset_closure (Subgroup.mem_comap.1 h)
  rw [this]; exact Subgroup.mem_comap
theorem isClosed_coe_semilocalUnipotent : IsClosed (SemilocalUnipotent S0 n : Set (SAdicSymplecticGroup F S0 n)) := by
  convert (isClosed_adelicRadicalSp (S0 := S0) (wtB n)).preimage (Continuous.prodMk_left (1 : FiniteAdelicSymplecticGroup F S0 n)) using 1
  exact Set.ext fun g => mem_semilocalUnipotent_iff_mem_radical
instance locallyCompactSpace_semilocalUnipotent : LocallyCompactSpace (SemilocalUnipotent (F := F) S0 n) := locallyCompactSpace_closed_subgroup isClosed_coe_semilocalUnipotent
end SymplecticTransfer.E6
