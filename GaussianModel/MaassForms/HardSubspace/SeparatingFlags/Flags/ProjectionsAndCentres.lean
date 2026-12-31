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

private theorem uniform (f : I → ℝ) : ∫ i, f i ∂(PMF.uniformOfFintype I).toMeasure = 𝔼 i, f i := by
  simp [PMF.integral_eq_sum, Finset.expect_eq_sum_div_card, ← Finset.mul_sum, div_eq_inv_mul]

omit [CompleteSpace α] in
private theorem random : Random (PMF.uniformOfFintype I).toMeasure y := .of_finite

theorem centre_le (x) : 𝔼 i, d2 (y i) (centre y) ^ 2 + d2 (centre y) x ^ 2 ≤ 𝔼 i, d2 (y i) x ^ 2 := by simpa only [uniform, centre] using (random y).variance x

@[simp] theorem centre_const (a : GaussianFoundations.Flag α) : centre (fun _ : I => a) = a := bary_const a

theorem centre_map {f : Map α β} (e : f.IsEmb) : centre (fun i => (y i).map f) = (centre y).map f := (random y).bary_map e

variable {y}

end

theorem centre_comp (e : J ≃ I) : centre (fun j => y (e j)) = centre y := by
  have u := centre_le y (centre fun j => y (e j))
  have v := centre_le (fun j => y (e j)) (centre y)
  have k x : 𝔼 j, d2 (y (e j)) x ^ 2 = 𝔼 i, d2 (y i) x ^ 2 := Fintype.expect_equiv e _ _ fun _ => rfl
  rw [k, k] at v; rw [d2_comm (centre y)] at u
  rw [← d2_eq_zero, ← sq_nonpos_iff]; linarith

variable {y z}

variable {L : Lin} [Ranked L] {ι κ : Type} [Finite ι] [Finite κ]

variable [Complete L]

end Maass.HardSubspace₂.SeparatingFlags₂.Flags
