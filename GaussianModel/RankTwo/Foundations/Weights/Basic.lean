import GaussianModel.RankTwo.Foundations.Mean
import GaussianModel.Foundations.Ultralimits.Diagonal

noncomputable section
namespace RankTwoForms
open Filter Topology

macro_rules | `(tactic| gcongr_discharger) => `(tactic| ((with_reducible show RankTwoForms.Bdd _); first | assumption | fun_prop))

variable {P Q α : Type*} {f g : P → ℝ} {s t : Set P} {a b c ε : ℝ}

namespace Bdd

theorem of_le (p : ∀ z, 0 ≤ f z) (le : ∀ z, f z ≤ g z) (h : Bdd g := by fun_prop) : Bdd f :=
  let ⟨_, h⟩ := h; of_mem fun z => ⟨p z, (le z).trans (le_of_abs_le (h z))⟩
@[fun_prop] theorem exp (h : Bdd f) : Bdd fun z => Real.exp (f z) := h.map Real.continuous_exp
@[fun_prop] theorem posPart (h : Bdd f) : Bdd fun z => (f z)⁺ := h.max (const 0)

@[fun_prop] theorem prod (s : Finset α) {f : α → P → ℝ} (h : ∀ a, Bdd (f a)) : Bdd fun z => ∏ a ∈ s, f a z := by
  simpa only [← Finset.prod_fn] using Finset.prod_induction (s := s) f Bdd (fun _ _ => mul) (const 1) fun a _ => h a

end Bdd

namespace Weight
variable (w : Weight P)

@[ext] theorem ext {w v : Weight P} (h : ∀ f, w f = v f) : w = v := DFunLike.ext _ _ h

protected theorem congr (h : ∀ z, f z = g z) : w f = w g := congrArg w (funext h)

@[gcongr] theorem mono' (b : Bdd f) (b' : Bdd g) (h : ∀ z, f z ≤ g z) : w f ≤ w g := w.mono h b b'

theorem le_mass_mul (h : ∀ z, f z ≤ c) (b : Bdd f := by fun_prop) : w f ≤ w.mass * c := by simpa using w.mono h
theorem abs_le_mass_mul (h : ∀ z, |f z| ≤ c) : |w f| ≤ w.mass * c := have b : Bdd f := ⟨c, h⟩; (w.abs_le b).trans (w.le_mass_mul h b.abs)
theorem const_le [w.IsMean] (h : ∀ z, c ≤ f z) (b : Bdd f := by fun_prop) : c ≤ w f := by simpa using w.mono h
theorem abs_le_const [w.IsMean] (h : ∀ z, |f z| ≤ c) : |w f| ≤ c := by simpa using w.abs_le_mass_mul h
@[simp] theorem prob_nonneg (s : Set P) : 0 ≤ w.prob s := w.mass_restrict s ▸ mass_nonneg _
@[simp] theorem prob_empty : w.prob ∅ = 0 := by simp [prob]
@[simp] theorem prob_univ : w.prob .univ = w.mass := by simp [prob]

theorem prob_union_add_inter (s t : Set P) : w.prob (s ∪ t) + w.prob (s ∩ t) = w.prob s + w.prob t := by
  simp only [prob, ← map_add, Set.indicator_union_add_inter_apply]

theorem prob_union (h : Disjoint s t) : w.prob (s ∪ t) = w.prob s + w.prob t := by simpa [h.inter_eq] using w.prob_union_add_inter s t
theorem prob_union_le (s t : Set P) : w.prob (s ∪ t) ≤ w.prob s + w.prob t := by simp [← w.prob_union_add_inter s t]
theorem prob_compl (s : Set P) : w.prob sᶜ = w.mass - w.prob s := eq_sub_of_add_eq (by simp [← w.prob_union disjoint_compl_left])
theorem prob_not (p : P → Prop) : w.prob {z | ¬p z} = w.mass - w.prob {z | p z} := w.prob_compl {z | p z}

theorem prob_inter_add_diff (s t : Set P) : w.prob (s ∩ t) + w.prob (s \ t) = w.prob s := by
  rw [← w.prob_union (Set.disjoint_left.2 fun _ a b => b.2 a.2)]; simp

@[gcongr] theorem prob_mono (h : s ⊆ t) : w.prob s ≤ w.prob t := by simp [← w.prob_inter_add_diff t s, Set.inter_eq_right.2 h]

@[simp] theorem prob_le_mass (s : Set P) : w.prob s ≤ w.mass := w.prob_univ ▸ w.prob_mono s.subset_univ
@[simp] theorem prob_le_one [w.IsMean] (s : Set P) : w.prob s ≤ 1 := (w.prob_le_mass s).trans_eq IsMean.mass_eq

@[simp] theorem mass_map (e : P → Q) : (w.map e).mass = w.mass := rfl
@[simp] theorem prob_map (e : P → Q) (s : Set Q) : (w.map e).prob s = w.prob (e ⁻¹' s) := rfl
@[simp] theorem mass_times (p b) : (w.times g p b).mass = w g := w.congr fun _ => mul_one _
@[simp] theorem prob_restrict (s t : Set P) : (w.restrict s).prob t = w.prob (s ∩ t) := by simp only [prob, restrict_apply, Set.indicator_indicator]

instance [h : w.IsMean] (e : P → Q) : (w.map e).IsMean := ⟨h.1⟩

def ae : Filter P := comk (w.prob · ≤ 0) (by simp) (fun _ h _ le => (w.prob_mono le).trans h) fun s a t b => (w.prob_union_le s t).trans (add_nonpos a b)

theorem ae_iff {p : P → Prop} : (∀ᶠ z in w.ae, p z) ↔ w.prob {z | ¬p z} = 0 := (w.prob_nonneg _).ge_iff_eq'
theorem ae_iff_prob {p : P → Prop} : (∀ᶠ z in w.ae, p z) ↔ w.prob {z | p z} = w.mass := by rw [ae_iff, prob_not, sub_eq_zero, eq_comm]
theorem frequently_iff {p : P → Prop} : (∃ᶠ z in w.ae, p z) ↔ 0 < w.prob {z | p z} := by simp only [Filter.Frequently, ae_iff, not_not, (w.prob_nonneg _).lt_iff_ne']

instance [w.IsMean] : w.ae.NeBot := (frequently_true_iff_neBot _).1 (w.frequently_iff.2 (by simp))

theorem nonempty [w.IsMean] : Nonempty P := nonempty_of_neBot w.ae

@[simp] theorem ae_map (e : P → Q) : (w.map e).ae = w.ae.map e := rfl

variable [w.IsMean]

end Weight
end RankTwoForms
