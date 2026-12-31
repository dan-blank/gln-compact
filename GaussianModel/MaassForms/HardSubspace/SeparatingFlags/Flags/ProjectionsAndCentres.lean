import GaussianModel.MaassForms.HardSubspace.OrthogonalCopies.NearestFlag

noncomputable section
namespace Maass.HardSubspace₂.SeparatingFlags₂.Flags
open GaussianFoundations GaussianFoundations.Flag Lin.Sub MeasureTheory Topology
open scoped BigOperators
variable {α β I J : Type} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
  {C D : GaussianFoundations.Flag α → Prop} {a b p q : GaussianFoundations.Flag α} {P : α → Prop} {w : ℝ}

theorem excess_step_le (a b : GaussianFoundations.Flag α) {s t : ℝ} (l : s < t) : exc (a t) (b s) ≤ dist a b / (t - s) := by
  refine (le_div_iff₀' (sub_pos.2 l)).2 <| Integrates.le (f := (Set.Ioc s t).indicator fun _ => exc (a t) (b s))
    ⟨continuous_const.integrableOn_Ioc.integrable_indicator measurableSet_Ioc, by simp [l.le]⟩ (integrates_dist a b) fun u => ?_
  by_cases m : u ∈ Set.Ioc s t
  · rw [Set.indicator_of_mem m]; exact le_trans (by gcongr; exacts [m.2, m.1.le]) (excess_le_dist₂ ..)
  · simp [m]

variable [CompleteSpace α] [CompleteSpace β]

variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] (y z : I → GaussianFoundations.Flag α)

section
local instance (priority := low) discrete : MeasurableSpace I := ⊤

def centre : GaussianFoundations.Flag α := bary (PMF.uniformOfFintype I).toMeasure y

@[simp] theorem centre_const (a : GaussianFoundations.Flag α) : centre (fun _ : I => a) = a := bary_const a

variable {y}

end

variable {y z}

variable {L : Lin} [Ranked L] {ι κ : Type} [Finite ι] [Finite κ]

variable [Complete L]

end Maass.HardSubspace₂.SeparatingFlags₂.Flags
