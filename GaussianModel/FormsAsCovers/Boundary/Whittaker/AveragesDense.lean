import GaussianModel.AllRanks.CuspForms.Whittaker.ColumnExpansion
import GaussianModel.AllRanks.CuspForms.RapidDecay
import GaussianModel.AllRanks.CuspForms.Dual
import GaussianModel.RankTwo.Automorphic.Measure.Poisson.Main
import GaussianModel.AllRanks.CuspForms.Whittaker
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Algebra.ProperAction.Basic
import GaussianModel.FormsAsCovers.Boundary.WhittakerInduction.Defs
import GaussianModel.AllRanks.RestrictionOfScalars.Measure
import Mathlib.Analysis.Complex.Tietze

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Boundary.Whittaker
open MeasureTheory Filter Topology Grand
open Matrix hiding vec

section
open 𝔸

def smoothPartitionBump (x : ℝ) : ℝ := (x + 1).smoothTransition - x.smoothTransition

open scoped Classical

def line (x : 𝔸) : ℝ := if x.2 ∈ multiples 1 then smoothPartitionBump x.1 else 0

end

open GaussianFoundations.Ideles RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Grand.Cusp
variable {n j : ℕ} [HasField n]

variable (n) in
def part (z : Adele (Fld n)) : ℝ := ∏ a, line (adeleCoordEquiv n z a)

instance instNeZeroNatFrank : NeZero (frank n) := ⟨(HasField.fieldRank_pos n).ne'⟩

variable (e : j + 1 = frank n)

def rows (g : GA (frank n) (Fld n)) : Frame n (j + 1) := fun i => g.1 (i.cast e)

end FormsAsCovers.Boundary.Whittaker
