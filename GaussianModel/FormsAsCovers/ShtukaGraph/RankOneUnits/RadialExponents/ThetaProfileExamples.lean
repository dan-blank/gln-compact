import GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.RadialExponents.Main
import GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.RadialExponents.InvariantThetaProfiles
import GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.RadialExponents.RadialConvolution
import GaussianModel.FormsAsCovers.FibrePowers.Bands.Main

namespace FormsAsCovers.Graph.Base
open GaussianFoundations Grand Grand.Far Grand.𝔸 Real Filter MeasureTheory FormsAsCovers.Powers.Bands
open scoped ContDiff Classical

variable {L L' : Lin} [World L] {n : ℕ} {Z : GaussianFoundations.Flow} {a b : ℝ → ℝ} {ε : ℝ}

theorem real_mem {S : Subgroup Z} (c : IsClopen (S : Set Z)) (t) : Z.real t ∈ S :=
  ((c.preimage Z.isometry_real.continuous).eq_univ ⟨0, by simp⟩).ge (Set.mem_univ t)

theorem indicator_mem_test_functions {S : Subgroup Z} (c : IsClopen (S : Set Z)) (two : ∀ {u v}, u ∉ S → v ∉ S → u * v ∈ S) (d : ContDiff ℝ ∞ a) (k : HasCompactSupport a) :
    (fun u => if u ∈ S then a (Z.pos u) else 0) ∈ Zeros.flowTestFunctions Z := by
  let σ : Zeros.URep Z :=
    { ι := Unit
      hom := ⟨⟨fun u => if u ∈ S then 1 else -1, by simp⟩, fun u v => by
        by_cases x : u ∈ S <;> by_cases y : v ∈ S <;> simp [x, y, mul_mem_cancel_left, mul_mem_cancel_right, two]⟩
      continuous := Continuous.if (p := (· ∈ S)) (fun _ m => (c.frontier_eq.le m).elim) continuous_const continuous_const
      unitary u := by by_cases x : u ∈ S <;> simp [x]
      real t := by simp [real_mem c] }
  convert Submodule.smul_mem _ (2⁻¹ : ℝ) (add_mem (Zeros.flowTestFunctions.comp_pos (Z := Z) d k) (Zeros.flowTestFunctions.mem d k (σ.entry_mem () ()))) using 1
  ext u; by_cases x : u ∈ S <;> simp [σ, x]; ring

variable [HasField n] [RankOne n] [Graph.IsGauss (Fld n)]

variable [NeZero n]

variable [Arith L] [World L'] [Sheaves L'] [Places L'] {N : Integers.Cover (thetaCode L) Z}

end FormsAsCovers.Graph.Base
