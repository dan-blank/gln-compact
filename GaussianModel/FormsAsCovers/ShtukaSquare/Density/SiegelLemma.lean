import GaussianModel.FormsAsCovers.ShtukaSquare.Density.Defs
import GaussianModel.FormsAsCovers.ShtukaSquare.Density.RuzsaCovering

noncomputable section

namespace FormsAsCovers.Blur.Dense
open GaussianFoundations.Laurent QuaternionForms Filter Topology Grand.Variety MulOpposite
open Set hiding mul_union
open Submodule (span subset_span span_le)
open scoped Pointwise

variable {K F I : Type} [OpField K] [OpField F] [Consts K F] {S S' : Set Site} {Λ Λ' V γ D : ℝ}

namespace Equation
variable (e : Equation K F)

variable [Countable I] [Serves K F] {X : Graded K F I}

abbrev copy (g : 𝔖) : Equation K F := ⟨e.ι, e.J, e.H, g • e.a, g • e.a', g • e.b, g • e.c, e.apart.smul g⟩

omit [Serves K F] in
variable {e} in
theorem Holds.copy {𝒞} (h : e.Holds 𝒞 γ) (g : 𝔖) : (e.copy g).Holds 𝒞 γ := fun E _ y x c => by
  obtain ⟨w, n, k⟩ := h E y x c
  refine ⟨g • w, by simpa, forall_mem_range.2 fun i => ?_⟩
  obtain ⟨b, k⟩ := k _ ⟨i, rfl⟩
  refine ⟨g • b, ?_⟩
  rw [show (e.copy g).row y x i = g • e.row y x i by simp [row, smul_sub, Finset.smul_sum], ← smul_mul', ← smul_sub]
  generalize e.row y x i - w * b = u at k; simpa using k

end Equation

end FormsAsCovers.Blur.Dense
