import GaussianModel.SteinbergForms.FilledFibre.Defs

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Divisor (Ample)
open Maass.Reduction.ValuationRanks.Valuations (diag)

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K]

namespace Divisor
variable {D E : Divisor n} {t : ℝ}

@[simp] theorem deg_single (l : Wall n) (r : ℝ) : deg (.single l r) = Pi.single l.side r := by
  ext k; simp [deg, Pi.single_apply]
theorem deg_nonneg (h : 0 ≤ D) : 0 ≤ deg D :=
  Finset.sum_nonneg fun l _ => smul_nonneg (h l) (Pi.single_nonneg.2 zero_le_one)
theorem deg_le (h : D ≤ E) : deg D ≤ deg E := by simpa using deg_nonneg (sub_nonneg.2 h)

variable (n) in
def std [NeZero n] : (Fin 2 → ℝ) →ₗ[ℝ] Divisor n := ∑ k, Finsupp.lsingle (Wall.coord k 0) ∘ₗ .proj k

theorem std_apply [NeZero n] (w) : std n w = ∑ k, .single (.coord k 0) (w k) := by simp [std]
@[simp] theorem deg_std [NeZero n] (w) : deg (std n w) = w := by
  ext k; fin_cases k <;> simp [std_apply]
end Divisor

abbrev pw {P : Type} (t : ℝ) : P → Bop K := fun _ => (Bop.power K t).1

namespace Off
omit [SteinbergRankThree.Datum]
variable {P : Type} {α : Type*} {S T : Set Site} {a b : P → Bop K}
@[simp] theorem zero : Off S (0 : P → Bop K) := fun _ => .zero
@[simp] theorem one : Off S (1 : P → Bop K) := fun _ => .one
@[simp] protected theorem pw {t} : Off S (pw t : P → Bop K) := fun _ => Bop.on_power ..
theorem add (h : Off S a) (k : Off S b) : Off S (a + b) := fun y => (h y).add (k y)
theorem sub (h : Off S a) (k : Off S b) : Off S (a - b) := fun y => (h y).sub (k y)
theorem mul (h : Off S a) (k : Off S b) : Off S (a * b) := fun y => (h y).mul (k y)
theorem neg (h : Off S a) : Off S (-a) := fun y => (h y).neg
theorem mono (h : Off T a) (l : S ⊆ T) : Off S a := fun y => (h y).mono (Set.compl_subset_compl.2 l)
theorem union (h : Off S a) (k : Off T a) : Off (S ∪ T) a := fun y => Set.compl_union S T ▸ (h y).inter (k y)
theorem right (h : Off (S ∪ T) a) : Off T a := h.mono Set.subset_union_right
protected theorem perm (h : Off S a) {g : Equiv.Perm Site} (f : ∀ s ∈ S, g s = s) : Off S (g • a) := fun y => by
  have := (h y).perm g
  rwa [Set.image_compl_eq g.bijective, Site.image_of_fix f] at this
theorem commute (h : Off S a) (k : ∀ y, (b y).On S) : Commute a b := funext fun y => (h y).commute (k y) disjoint_compl_left
end Off

namespace Forms
variable (Y : Forms n K) {D E F : Divisor n} {a b : Y.Pt → Bop K} {S : Set Site}

theorem mul_mem' (h : a ∈ Y.forms D) (k : b ∈ Y.forms E) (e : D + E = F := by abel1) : a * b ∈ Y.forms F := e ▸ Y.mul_mem h k
theorem one_mem (h : 0 ≤ D) : 1 ∈ Y.forms D := Y.forms_mono h (Y.const_mem 1)

def ring : Subring (Y.Pt → Bop K) where
  carrier := {a | ∃ D, a ∈ Y.forms D}
  zero_mem' := ⟨0, zero_mem _⟩
  one_mem' := ⟨0, Y.const_mem 1⟩
  neg_mem' h := h.imp fun _ => neg_mem
  add_mem' := fun ⟨D, h⟩ ⟨E, k⟩ => ⟨D ⊔ E, add_mem (Y.forms_mono le_sup_left h) (Y.forms_mono le_sup_right k)⟩
  mul_mem' := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, Y.mul_mem h k⟩

end Forms

namespace Frames
variable (Y : Frames n K) {D E F : Divisor n} {a b : Y.Pt → Bop K} {α : Type*}

structure Acts (D E : Divisor n) (a : Y.Pt → Bop K) : Prop where
  mem : a ∈ Y.forms (E - D)
  off : Off Y.sites a

abbrev app (D E : Divisor n) (a : Y.Pt → Bop K) := sub.onMap (Y.act D E a)

namespace Acts
variable {Y}
theorem of_mem (h : a ∈ Y.forms F) (o : Off Y.sites a) (e : F = E - D := by abel1) : Y.Acts D E a := ⟨e ▸ h, o⟩
theorem zero : Y.Acts D E 0 := ⟨zero_mem _, .zero⟩
theorem one (h : D ≤ E) : Y.Acts D E 1 := ⟨Y.one_mem (sub_nonneg.2 h), .one⟩
theorem const {c : Bop K} (h : c.On Y.sitesᶜ) : Y.Acts D D fun _ => c := of_mem (Y.const_mem c) fun _ => h
theorem add (h : Y.Acts D E a) (k : Y.Acts D E b) : Y.Acts D E (a + b) := ⟨add_mem h.1 k.1, h.2.add k.2⟩
theorem sub (h : Y.Acts D E a) (k : Y.Acts D E b) : Y.Acts D E (a - b) := ⟨sub_mem h.1 k.1, h.2.sub k.2⟩
theorem neg (h : Y.Acts D E a) : Y.Acts D E (-a) := ⟨neg_mem h.1, h.2.neg⟩
theorem mul (h : Y.Acts E F a) (k : Y.Acts D E b) : Y.Acts D F (a * b) := ⟨Y.mul_mem' h.1 k.1, h.2.mul k.2⟩
theorem act_add (h : Y.Acts D E a) (k : Y.Acts D E b) : Y.act D E (a + b) = Y.act D E a + Y.act D E b := Y.act_add h.1 k.1 h.2 k.2
theorem act_mul (h : Y.Acts E F a) (k : Y.Acts D E b) : Y.act D F (a * b) = (Y.act E F a).comp (Y.act D E b) := Y.act_mul h.1 k.1 h.2 k.2
theorem act_sub (h : Y.Acts D E a) (k : Y.Acts D E b) : Y.act D E (a - b) = Y.act D E a - Y.act D E b := by
  rw [eq_sub_iff_add_eq, ← (h.sub k).act_add k, sub_add_cancel]
@[simp] theorem _root_.SteinbergForms.Filling.Frames.act_zero : Y.act D E 0 = 0 := by simpa using (zero (Y := Y) (D := D) (E := E)).act_sub zero
theorem one_comp (h : Y.Acts D E a) : (Y.act E E 1).comp (Y.act D E a) = Y.act D E a := by rw [← (one le_rfl).act_mul h, one_mul]
theorem image_le (h : Y.Acts D E a) (X) : (Y.act D E a).image X ≤ Y.frame E := by
  rw [← h.one_comp, Lin.Map.image_comp]; exact Lin.Map.image_mono _ le_top
theorem act_le_sub (h : Y.Acts D E a) (M) : (Y.act D E a).act M ≤ Data.sub (Y.frame E) := span_le_iff.1 (by simpa using h.image_le _)

theorem on (h : Y.Acts D E a) {S} (o : ∀ y, (a y).On S) : On (Y.sites ∪ S) (Y.act D E a).graph := by
  obtain ⟨T, c, t⟩ := Y.exists_on h.1
  refine ⟨Y.sites ∪ T ∩ S, by gcongr; simp, Y.countable.union (c.mono (by simp)), fun g f => ?_⟩
  have e : g • a = a := funext fun y => ((t y).inter (o y)).fixed fun s m => f s (.inr m)
  rw [Hom.map_graph, ← Y.act_perm h.1 h.2 fun s m => f s (.inl m), e]
end Acts

namespace List
variable {Y} (v : Y.List)

structure Vanishes (D : Divisor n) (t : ℝ) (a : Y.Pt → Bop K) : Prop where
  mem : a ∈ Y.forms D
  le : ∀ᶠ y in Y.large, ‖a y‖ ≤ (ℓ : ℝ) ^ (v.weight y D - t)

def rank (a : Y.Pt → Bop K) : ℝ := v.mean fun y => (a y).rank
abbrev jets (E : Divisor n) : K.Sub (Fin (Y.dim E)) := (v.jet E E).range
abbrev onJets (E : Divisor n) (a : Y.Pt → Bop K) := diag (Fin (Y.dim E)) (Bop.val (v.value a))
end List
end Frames

end SteinbergForms.Filling
