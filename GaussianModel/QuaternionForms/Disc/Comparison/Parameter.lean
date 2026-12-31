import GaussianModel.QuaternionForms.Disc.Comparison.Charts

noncomputable section
namespace QuaternionForms.DiscComparison
open GaussianFoundations.Laurent Set Function Filter MulOpposite
open PowerSeries (X C coeff)
open scoped PowerSeries ENNReal

variable {k F : Type} [OpField k] [VField F] {a b : 𝒪 F} {s : ℝ} {n : ℕ}

theorem exists_head (n) : ∃ H : Submodule kᵐᵒᵖ (ℕ → k), H.FG ∧ H ⊔ tail n = ⊤ :=
  ⟨.span _ (unit '' Iio n), Submodule.fg_span (toFinite _), eq_top_iff.2 fun φ _ => Submodule.mem_sup.2 ⟨_,
    sum_mem fun i m => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_range.1 m, rfl⟩), _, sub_mem_tail φ n, add_sub_cancel ..⟩⟩

theorem finite_of_tail {N : Submodule kᵐᵒᵖ (ℕ → k)} (h : tail n ≤ N) : Module.Finite kᵐᵒᵖ ((ℕ → k) ⧸ N) := by
  obtain ⟨H, f, e⟩ := exists_head (k := k) n
  exact ⟨(N.map_mkQ_eq_top H).2 (top_unique (by grw [← e, h, sup_comm])) ▸ f.map _⟩

namespace Space

variable (U : Space F)

def image (a : 𝒪 F) : Submodule (Const F)ᵐᵒᵖ (ℕ → Const F) := ⨅ n, tail n ⊔ (U.row a).lin.range

structure Basis (T : SeriesSpace F) where
  α : (Row (Const F))ˣ
  ξ : 𝒪 F
  apart : ξ ⫫ U.sites
  sites : Lies (range T.frame) U.sites
  lies : Lies (range T.frame) α.1
  var : U.row ξ * α.1 = α.1 * toeplitzHom X
  act {a : 𝒪 F} : a ⫫ T.frame → U.row a * α.1 = α.1 * toeplitzHom (T.act a)

end Space
end QuaternionForms.DiscComparison
