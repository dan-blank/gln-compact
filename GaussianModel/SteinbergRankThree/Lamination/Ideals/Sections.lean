import GaussianModel.SteinbergRankThree.Lamination.Ideals.RealExponentWeights
import GaussianModel.SteinbergRankThree.Lamination.Diagonals.Frame
import GaussianModel.SteinbergRankThree.Lamination.Forests.BrianconSkoda
import GaussianModel.SteinbergRankThree.Surface.Frames.Kernels

noncomputable section

namespace SteinbergRankThree.Lam.Ideals

open GaussianFoundations Maass RankTwoForms Half Function Filter Topology Finset
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι κ : Type} [Fintype ι] [DecidableEq ι] {T : DisjointFramings K ι}
  {h : ι → Gt} {a b : ι} {ψ : Profile 𝔾} {x y : (ι → G) → (ι → Hs) → ℝ≥0} {t w ε : ℝ} {n : ℕ}

variable (T) in
def sec (x : (ι → G) → (ι → Hs) → ℝ≥0) : K.Sub Unit := T.source.sub (T.ideal fun i g z => x g z ^ σ.N i)

variable (T) in
abbrev frame (h : ι → Gt) (a : ι) : Frame K 𝔾 Point := (T a).frame.translate (h a)

variable [Fintype κ] [Nonempty κ]

def back {G : HaarGroup} (ψ : Profile G) (h : ι → G) (a b : ι) : Profile G := (h b • ψ).about (h a)⁻¹

omit [Datum] [Fintype ι] [DecidableEq ι] in
@[simp] theorem back_apply {G : HaarGroup} (ψ : Profile G) (h : ι → G) (u) : back ψ h a b u = ψ ((h b)⁻¹ * u * h a) := by simp [back, mul_assoc]

omit [Datum] [Fintype ι] [DecidableEq ι] in
theorem peak_back {G : HaarGroup} (ψ : Profile G) (h : ι → G) : (back ψ h a b).peak = ψ.peak := by simp [back]

section

variable (s : Sparse graphSpread (support ψ))
include s

theorem sparse_back : Sparse graphSpread (support (back ψ h a b)) := (s.translate (h b)⁻¹ (h a)).mono le_rfl fun u m => (back_apply ψ h u).symm.trans_ne m

end

variable (T ψ) in
structure Fits : Prop where
  sparse : Sparse graphSpread (support ψ)
  wide : ∀ a, graphCostWidth * ψ.peak < (T a).w

variable (f : Fits T ψ)
include f

theorem Fits.le (u) : graphCostWidth * back ψ h a b u ≤ (T a).w ⊓ (T b).w := by grw [back_apply, ψ.le_peak]; exact le_inf (f.wide a).le (f.wide b).le

end SteinbergRankThree.Lam.Ideals
