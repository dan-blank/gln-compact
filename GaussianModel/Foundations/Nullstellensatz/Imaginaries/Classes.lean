import GaussianModel.Foundations.Nullstellensatz.Imaginaries.SeparablyClosed
import GaussianModel.Foundations.Nullstellensatz.Flat.Main

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Imaginaries
open Galois Filter Topology Set Lin.Sub

variable {V : ℕ → Type} {K L Ω : Lin} [Tensor K] [Complete K] [Tensor L] [Complete L] [Tensor Ω] [Complete Ω] {τ τ' : TypeOverField K V}
  {D : TypeOverField K (SumIndex V V) → ℝ}

def FlatType (τ : TypeOverField K V) : Prop := ∃ (E : Extension K) (B : _), FlatExt E.j ∧ typeOver E.j B = τ

variable (C : Closure K)

omit [Complete Ω] in
@[simp] theorem twist_comp (j : SitedFieldEmbedding C.Ω Ω) (g) : (j.comp (C.ρ g)).comp C.j = j.comp C.j :=
  SitedFieldEmbedding.ext fun _ _ X => congrArg (j ·) (C.ρ.fixed_apply.1 (C.fixed.ge (C.j.range_self X)) g)

variable (rich : Rich K)
include rich

theorem topHasPackingsAndExchange_of_range_le {F : SubField C.Ω} (l : C.j.range ≤ F) : F.Rich := C.largest.1.top.rich_of_intermediate (rich.image C.j) l le_top

theorem separablyClosed : SeparablyClosed C.Ω := fun E g ι _ X => by
  obtain ⟨L, _, _, i, l, h⟩ := theorem_B rich
  obtain ⟨σ, s, -⟩ := theorem_B_unique C.largest l
  obtain ⟨Y, e⟩ := h _ (E.j.comp σ) (by convert g using 1; ext κ _ Y; simpa using (Function.Surjective.exists (p := (E.j · = Y)) (@s κ _)).symm) X
  exact ⟨_, e⟩

variable {C} (fl : FlatType τ)
include fl

variable [Spectral] (sep : UltraproductSeparablyClosed) (h : IsCompactInvariant τ D)
include sep h

end GaussianFoundations.Nullstellensatz.Imaginaries
