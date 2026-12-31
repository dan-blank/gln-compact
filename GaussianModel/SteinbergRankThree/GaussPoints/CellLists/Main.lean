import GaussianModel.SteinbergRankThree.GaussPoints.CellLists.ThinTubes
import GaussianModel.SteinbergRankThree.GaussPoints.Cells.Embeddings

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Filter Topology Fibre RankTwoForms RankTwoForms.ValuedField Hodge Gauss.Lists
open scoped ENNReal NNReal

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ} {x : Place W σ} {δ : ℝ}

namespace Setting
variable (𝓢 : Setting 𝓜 x)

theorem keeps_const : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : 𝓜.Fn.Sub ι⦄, 𝓜.v.const X → 𝓢.V.const (𝓢.old X) := fun _ _ _ => 𝓢.toOver.carries.const

instance : KeepsPackings (𝓢.B.c.comp (𝓢.old.toPoint.toPPoint 𝓜.v.const) 𝓢.keeps_const) := ⟨fun ι _ _ => by
  obtain ⟨Φ, p, q⟩ := x.packings ι
  refine ⟨𝓜.const Φ, p.hom 𝓜.const.toHom, 𝓜.const_eq.ge (by simp), ?_⟩
  change IsPacking (𝓢.B.c (𝓢.old (𝓜.const Φ)))
  rw [𝓢.const_compatibility, c_const, ← 𝓢.scales.res_red]; exact q.hom 𝓢.scales.res.toHom⟩

end Setting

theorem Lists.Near.old {Γ A} (n : Near Γ A δ) {𝓢 : Setting 𝓜 x} (y : 𝓢.B.Rat) (w) (z : (Γ.map 𝓢.old).order y w ≠ 0) : w.centre.gap y (𝓢.old A) ≤ δ :=
  n (y.restrict 𝓢.old 𝓢.keeps_const) (w.restrict 𝓢.old 𝓢.keeps_const) (order_map 𝓢.old 𝓢.keeps_const Γ y w ▸ z)

variable [𝓜.v.Pointed]

variable (contacts : 𝓜.v.HasContacts) (A : 𝓜.Fn.Sub Unit) (d : 0 < δ)
include contacts d

end SteinbergRankThree.Gauss
