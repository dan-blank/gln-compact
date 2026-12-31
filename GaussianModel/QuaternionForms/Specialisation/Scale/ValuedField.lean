import GaussianModel.QuaternionForms.Specialisation.Scale.Splitting
import GaussianModel.QuaternionForms.ValuedField.Row.Results
import GaussianModel.QuaternionForms.ValuedField.Residue.Results
import GaussianModel.QuaternionForms.Rings.Action.Defs

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology Special.Place

variable {L E F : Type} [CField L] [OpField E] [VField F] {s s' : ℝ}

namespace Special.Scale

variable {z : Special L E} {τ : L}

@[irreducible] def ofValued (φ : F →ₒ L) (h : ∀ a, 0 < v a → z.Vanishes (φ a)) : z.Scale where
  Has s s' τ := ∃ a, Within s s' a ∧ φ a = τ
  isUnit := fun ⟨_, w, e⟩ => e ▸ w.unit.map φ
  smul g := fun ⟨_, w, e⟩ => ⟨_, w.smul g, by simp [e]⟩
  mul := fun ⟨_, w, e⟩ ⟨_, u, f⟩ _ => ⟨_, w.mul u, by simp [e, f]⟩
  inverse := fun ⟨a, w, e⟩ => ⟨_, w.inverse, .symm (inverse_eq (by rw [← e, ← map_mul, Ring.mul_inverse_cancel a w.unit, map_one]))⟩
  exists_has l := let ⟨a, w⟩ := exists_within F l; ⟨_, _, _, le_rfl, le_rfl, a, w, rfl⟩
  vanishes := fun ⟨a, w, e⟩ p => e ▸ h a ((EReal.coe_pos.2 p).trans_le w.le)

variable {φ : F →ₒ L} {h : ∀ a, 0 < v a → z.Vanishes (φ a)}

theorem has_ofValued : (ofValued φ h).Has s s' τ ↔ ∃ a, Within s s' a ∧ φ a = τ := by unfold ofValued; rfl

@[simp] theorem val_ofValued (a : F) : (ofValued φ h).val (φ a) = v a := by
  have le (a) : v a ≤ (ofValued φ h).val (φ a) := le_of_reals fun s l => by
    obtain ⟨r, m, l⟩ := EReal.exists_between_coe_real l
    obtain ⟨t, n, l⟩ := EReal.exists_between_coe_real l
    norm_cast at m n
    obtain ⟨τ, w⟩ := exists_within F (neg_lt_neg m)
    simpa using (ofValued φ h).le_val_of_finite (a := φ a) (has_ofValued.2 ⟨τ, w, rfl⟩)
      (map_mul φ a τ ▸ (h _ ((EReal.coe_pos.2 (by linarith)).trans_le (le_v_mul l.le w.le))).1)
  refine (le a).antisymm' (le_of_reals fun s l => le_v_of_rks ?_)
  obtain ⟨r, m, l⟩ := EReal.exists_between_coe_real l
  obtain ⟨b, k⟩ := exists_splits s a
  have := vanishes_of_pos _ ((EReal.coe_pos.2 (by norm_cast at m; linarith)).trans_le (le_val_mul _ l.le (k.inv.trans (le b)) le_rfl))
  rw [← k.rank_left, ← φ.rank_map, map_mul, this.eq_zero_of_idem (by simp only [← map_mul, k.idem_left]), norm_zero]

@[simp] theorem mem_tight_ofValued (a : F) : φ a ∈ (ofValued φ h).tight :=
  (coe_tight _).ge (map_mem_closure φ.continuous (VField.isValuation.dense a) fun _ _ => by simpa)

end Special.Scale

namespace Special.Centred

variable {z : Special F E} (h : z.Centred) {a c : F}
include h

theorem v_nonneg (f : a ∈ z.finite) : 0 ≤ v a := (Scale.val_nonneg _ f).trans_eq (Scale.val_ofValued (φ := .id F) (h := h) a)

theorem vanishes (n : rks 0 a = 0) : z.Vanishes a := z.isClosed_vanishes.closure_subset <| Metric.mem_closure_iff.2 fun _ p =>
  (exists_of_rks_lt (n.trans_lt p)).imp fun b k => ⟨h k.1, dist_eq_norm a b ▸ k.2⟩

theorem rank_le (a : F) : ‖z a‖ ≤ rks 0 a := by
  by_cases f : a ∈ z.finite
  · refine le_of_forall_gt fun _ l => ?_
    obtain ⟨b, p, l⟩ := exists_of_rks_lt l
    simpa [z.map_sub f (h p).1, (h p).2] using (z.rank_le _).trans_lt l
  · simp [z.junk f]

theorem of_const (m : c ∈ consts F) (n : rks 0 (a - c) = 0) : a ∈ z.finite ∧ z a = z c := by
  obtain ⟨f, e⟩ := h.vanishes n
  exact ⟨by simpa using add_mem f (z.finite.const_mem m), by simpa [e] using z.map_add f (z.finite.const_mem m)⟩

end Special.Centred

namespace Special.Place

variable (F) in
def integral : CSubring F := ⟨integers F, fun _ => v_const_nonneg, by simp⟩

theorem resolves_integral : (integral F).Resolves := fun a => by
  obtain ⟨γ, h⟩ := (eventually_isRow a (-1)).exists
  obtain ⟨c, p, e⟩ := h.right
  exact ⟨γ, γ.mem, -c, neg_mem p, by linear_combination (norm := noncomm_ring) e⟩

end Special.Place

namespace NHom

variable (x : 𝒪 F →ᵣ E) {a : F}

def special (x : 𝒪 F →ᵣ E) : Special F E := .extend resolves_integral x

theorem mem_special (h : 0 ≤ v a) : a ∈ x.special.finite := Special.le_extend resolves_integral x h
@[simp] theorem special_coe (a : 𝒪 F) : x.special a = x a := Special.extend_coe resolves_integral x a

variable {x} (h : ∀ a : 𝒪 F, 0 < v (a : F) → x a = 0)
include h

theorem centred_special : x.special.Centred := fun a p => ⟨x.mem_special p.le, (x.special_coe (.mk a p.le)).trans (h _ p)⟩
theorem mem_special_iff : a ∈ x.special.finite ↔ 0 ≤ v a := ⟨(centred_special h).v_nonneg, x.mem_special⟩

end NHom

theorem Special.Place.mem_red {a : F} : a ∈ red.special.finite ↔ 0 ≤ v a := NHom.mem_special_iff fun _ => red_eq_zero_of_pos

@[simp] theorem Entire.v_nonneg (a : Entire F) : 0 ≤ v (a : F) := mem_red.1 (Special.coe_entire_mem _ a)

variable (F) in
def Entire.toInt : Entire F →ᵣ 𝒪 F := ⟨⟨⟨⟨fun a => .mk (a : F) a.v_nonneg, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩, fun _ _ => rfl⟩

@[simp] theorem Entire.coe_toInt (a : Entire F) : (toInt F a : F) = a := rfl

end QuaternionForms
