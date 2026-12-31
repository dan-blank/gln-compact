import GaussianModel.QuaternionForms.Length.Theorems
import GaussianModel.QuaternionForms.ValuedField.Main
import GaussianModel.QuaternionForms.Rings.Main

noncomputable section
namespace QuaternionForms.Text.Parts
open GaussianFoundations.Laurent Set Function Filter Topology
open scoped ENNReal Pointwise

variable {E : Type} [VField E] {x y e e' m u : E} {s s' ε : ℝ} {g : 𝔖}

variable (E) in
abbrev Lat := Submodule (𝒪 E)ᵐᵒᵖ E

def lat (x : E) : Lat E := (𝒪 E)ᵐᵒᵖ ∙ x

def space (x : E) : Lat E := (img x).restrictScalars _

variable (E) in
def ball (s : ℝ) : Lat E := ⟨⟨⟨{x | (-s : ℝ) ≤ v x}, le_v_add⟩, by simp⟩, fun c x h => le_trans h (v_le_mul_right c.unop.v_nonneg x)⟩

variable {U U' : Lat E} {L : ℕ → Lat E}

theorem mem_lat : y ∈ lat x ↔ x ∣ᵥ y := Levels.mem_span_field
@[simp] theorem lat_le : lat x ≤ U ↔ x ∈ U := Submodule.span_singleton_le_iff_mem ..
@[simp] theorem self_mem_lat (x : E) : x ∈ lat x := lat_le.1 le_rfl
@[simp] theorem smul_lat (u x : E) : u • lat x = lat (u * x) := by simp [lat, Submodule.smul_span]
def IsSummand (U : Lat E) (s : ℝ) (e : E) : Prop := ∃ m b, U = lat m ∧ Splits (-s) m b ∧ e = m * b

def rkAt (U : Lat E) (s : ℝ) : ℝ := ⨆ x : U, rks (-s) x.1

theorem le_rkAt (h : x ∈ U) : rks (-s) x ≤ rkAt U s := le_ciSup (f := fun x : U => rks (-s) x.1) ⟨1, forall_mem_range.2 (by simp)⟩ ⟨x, h⟩
namespace IsSummand
variable (h : IsSummand U s e)
include h

theorem int : 0 ≤ v e := by obtain ⟨m, b, -, t, rfl⟩ := h; exact t.left

theorem rank : ‖e‖ = rkAt U s := by
  obtain ⟨m, b, rfl, t, rfl⟩ := h
  exact t.rank_left.trans ((le_rkAt (by simp)).antisymm (ciSup_le fun x => (mem_lat.1 x.2).rks_le _))

end IsSummand

end QuaternionForms.Text.Parts
