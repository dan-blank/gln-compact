import GaussianModel.SteinbergRankThree.Picard.Nets.Stars.Defs

noncomputable section

namespace SteinbergRankThree

open GaussianFoundations Maass RankTwoForms Half Lam Upper Function
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] (L : Label K Hs Γ G) {W : Set ℝ} {S : Set Site}

namespace Lam.Label

theorem dim_canonical_le {w : ℝ} (p : 0 < w) : dim (L.sections (canonical w)) ≤ .ofReal (L.cellUnit * (rate * w) ^ 2) := by
  have d : Apart fun _ : Unit => L := Subsingleton.pairwise
  have h := dim_star_le (Label.pi _ d) (o := ()) (p := 0) (.pi fun _ => keeps_metric w) (fun _ => p) (fun _ => .zero) (by simp)
  rw [dim_map_eq fun s m z => (mem_sections.1 m).1.symm.trans
    (along_eq_zero (δ := 1) (t := 0) ((Submodule.Quotient.mk_eq_zero _).1 z) .nil (by simp) .univ (by simp))] at h
  have k (s) : Separate (fun _ : Unit => L) fun _ => s := ⟨fun _ => .univ, Subsingleton.pairwise, fun _ => ⟨le_top, fun z => (s z).exists_on.choose_spec.2.mono le_top⟩⟩
  have e (s z) : d.tensor (fun _ => s) z = s (z ()) := by simp [d.tensor_apply (k s), Bop.prod]
  let Φ : L.Fun →ₗ[(Bop K)ᵐᵒᵖ] (Label.pi _ d).Fun := ⟨⟨fun s => d.tensor fun _ => s, fun _ _ => by ext1; simp [e]⟩, fun _ _ => by ext1; simp [e]⟩
  rw [← dim_map_eq (f := Φ) fun s _ o => Jets.Fun.ext fun z => (e s fun _ => z).symm.trans (DFunLike.congr_fun o _)]
  refine ((dim_mono ?_).trans h).trans (by simp [Cuts.cellUnit, mul_div_assoc])
  exact Submodule.map_le_iff_le_comap.2 fun s m => d.tensor_mem_sections (k s) fun _ => m

end Lam.Label

end SteinbergRankThree
