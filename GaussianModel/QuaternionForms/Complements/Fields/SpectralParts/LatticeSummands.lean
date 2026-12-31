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
theorem mem_space : y ∈ space x ↔ x ∣ y := mem_img
@[simp] theorem lat_le : lat x ≤ U ↔ x ∈ U := Submodule.span_singleton_le_iff_mem ..
@[simp] theorem self_mem_lat (x : E) : x ∈ lat x := lat_le.1 le_rfl
theorem mul_mem_lat (h : x ∈ U) (i : 0 ≤ v y) : x * y ∈ U := U.smul_mem (.op (.mk y i)) h
@[simp] theorem smul_lat (u x : E) : u • lat x = lat (u * x) := by simp [lat, Submodule.smul_span]
theorem mem_smul : y ∈ u • U ↔ ∃ x ∈ U, u * x = y := .rfl

theorem lat_row (r : IsRow x y m) : lat x ⊔ lat y = lat m :=
  let ⟨_, _, a, b, e⟩ := r.span
  le_antisymm (by simp [mem_lat, r.left, r.right]) (lat_le.2 (e ▸ Submodule.add_mem_sup (mul_mem_lat (by simp) a) (mul_mem_lat (by simp) b)))

def core (U : Lat E) : RIdeal E := .mk' {x | ∀ y, x * y ∈ closure (U : Set E)} (by simpa using subset_closure U.zero_mem)
  (fun _ h _ k y => add_mul _ _ y ▸ U.toAddSubmonoid.topologicalClosure.add_mem (h y) (k y)) fun _ h b y => mul_assoc _ b y ▸ h _

def IsSummand (U : Lat E) (s : ℝ) (e : E) : Prop := ∃ m b, U = lat m ∧ Splits (-s) m b ∧ e = m * b

def rkAt (U : Lat E) (s : ℝ) : ℝ := ⨆ x : U, rks (-s) x.1

theorem le_rkAt (h : x ∈ U) : rks (-s) x ≤ rkAt U s := le_ciSup (f := fun x : U => rks (-s) x.1) ⟨1, forall_mem_range.2 (by simp)⟩ ⟨x, h⟩
namespace IsSummand
variable (h : IsSummand U s e)
include h

theorem idem : e * e = e := by obtain ⟨m, b, -, t, rfl⟩ := h; exact t.idem_left
theorem int : 0 ≤ v e := by obtain ⟨m, b, -, t, rfl⟩ := h; exact t.left

theorem rank : ‖e‖ = rkAt U s := by
  obtain ⟨m, b, rfl, t, rfl⟩ := h
  exact t.rank_left.trans ((le_rkAt (by simp)).antisymm (ciSup_le fun x => (mem_lat.1 x.2).rks_le _))

theorem inclusions : e • ball E s ≤ U ∧ U ≤ space e ⊔ ball E s := by
  obtain ⟨m, b, rfl, t, rfl⟩ := h
  refine ⟨fun _ k => ?_, lat_le.2 (Submodule.mem_sup.2 ⟨m * b * m, mem_space.2 ⟨_, rfl⟩, _, t.rest, by simp⟩)⟩
  obtain ⟨y, l, rfl⟩ := mem_smul.1 k
  exact mem_lat.2 ⟨_, le_v_mul_of_le (r := 0) t.inv l (by simp), mul_assoc ..⟩

theorem near (k : IsSummand U' s' e') (l : U' ≤ U) : (s' - s : ℝ) ≤ v ((1 - e) * e') := le_v_of_forall_lt fun r p => by
  obtain ⟨τ, w⟩ := exists_within E (show -s' < -s - r by linarith)
  obtain ⟨_, a, y, b, f⟩ := Submodule.mem_sup.1 (h.inclusions.2 (l (k.inclusions.1 (mem_smul.2 ⟨τ, w.le, rfl⟩))))
  obtain ⟨x, rfl⟩ := mem_space.1 a
  rw [← Ring.mul_inverse_cancel_right τ e' w.unit, ← f, ← mul_assoc, mul_add, ← mul_assoc, sub_mul 1 e e, h.idem, one_mul, sub_self, zero_mul, zero_add]
  exact le_v_mul_of_le (le_trans b (v_le_mul_left (le_v_sub v_one.ge h.int) y)) w.inv (by linarith)

end IsSummand

end QuaternionForms.Text.Parts
