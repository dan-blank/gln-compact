import GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Basic.Mean
import GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Statements

noncomputable section
namespace SteinbergRankThree.Separation
open GaussianFoundations Lin.Sub Filter Topology

variable {K : Lin} [Tensor K] {ι κ J T : Type} [Finite κ] [TopologicalSpace T]

namespace Val
variable (P : Val K) (X Y : K.Sub κ)

theorem excess_reduction_le₃ : exc (P.red X) (P.red Y) ≤ exc X Y := (RankTwoForms.ValuedField.red.toSpec.excess_spec_le ..).trans_eq (by simp)
theorem dist_red_le : dist (P.red X) (P.red Y) ≤ dist X Y := add_le_add (P.excess_reduction_le₃ ..) (P.excess_reduction_le₃ ..)
@[fun_prop] theorem continuous_red {X : T → K.Sub κ} (h : Continuous X) : Continuous fun t => P.red (X t) := (LipschitzWith.mk_one P.dist_red_le).continuous.comp h

end Val

namespace Coords
variable [Datum] (𝒞 : Coords K) {ε : ℝ}

@[fun_prop] theorem continuous_val (a y s) : Continuous (𝒞.val a y s) := continuous_iff_continuousAt.2 fun u => by
  rw [ContinuousAt, ← map_add_left_nhds_zero, tendsto_map'_iff]
  exact Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun _ e => (𝒞.continuous a e).mono fun _ h => h y s u

section
variable (P : Val K) (R : ℝ) (a : 𝒞.A) (y y' y'' : CMPoint) (u u' u'' v v' : Addr)

@[simp] theorem gap_self : 𝒞.gap P a y y u u = 0 := dist_self _
@[fun_prop] theorem continuous_gap {u u' : T → Addr} (h : Continuous u) (h' : Continuous u') : Continuous fun t => 𝒞.gap P a y y' (u t) (u' t) := by
  unfold gap; fun_prop

@[simp] theorem meanGap_self : 𝒞.meanGap P R a y y u u = 0 := by simp [meanGap]
@[simp] theorem meanGap_zero : 𝒞.meanGap P 0 a y y' u u' = 𝒞.gap P a y y' u u' := by simp [meanGap]
@[fun_prop] theorem continuous_meanGap {u u' : T → Addr} (h : Continuous u) (h' : Continuous u') : Continuous fun t => 𝒞.meanGap P R a y y' (u t) (u' t) := by
  unfold meanGap; fun_prop

variable {a v v'}

end

variable {𝒞}

@[fun_prop] theorem Letter.continuous_val (l : 𝒞.Letter ι) (y) {u : T → ι → Addr} {v : T → Addr} (a : Continuous u) (b : Continuous v) :
    Continuous fun t => l.val y (u t) (v t) := by unfold Letter.val; fun_prop

namespace Gauge
variable [Finite J] (P : Val K) (Γ : 𝒞.Gauge ι J) (y : ι → CMPoint) {Y Y' : Addr → P.L.Res.Sub (J × Unit)}

@[fun_prop] theorem continuous_result {u : T → ι → Addr} (h : Continuous Y) (a : Continuous u) : Continuous fun t => Γ.result P y Y (u t) := by
  unfold result; fun_prop

end Gauge
end Coords
end SteinbergRankThree.Separation
