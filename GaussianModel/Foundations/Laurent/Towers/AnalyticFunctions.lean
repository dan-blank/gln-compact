import GaussianModel.Foundations.Laurent.Dirichlet.OuterFunctions

noncomputable section
namespace GaussianFoundations.Laurent.Dirichlet.AnalyticTower
open Set Function Ser

variable {F : Type} [OpField F]

variable (F) in
abbrev Points := ℕ → Point (C (F := F))

variable {d i l : ℕ} {X Y : Points F → Ser (Ser F)} {p q : Points F} {Z : Ser (Ser F)} {r : ℝ} {ι : Type*}

inductive Poly (d : ℕ) : (Points F → Ser (Ser F)) → Prop
  | const (Z : _) (h : Z ∈ series _ := by is_series) : Poly d fun _ => Z
  | var {i X : _} (m : ℤ) : i < d → Poly d X → Poly d fun p => (p i).val ^ m • X p
  | add {X Y : _} : Poly d X → Poly d Y → Poly d fun p => X p + Y p

namespace Poly

theorem mul (h : Poly d X) (k : Poly d Y) : Poly d fun p => X p * Y p := by
  induction h with
  | const Z h => induction k with
    | const _ s => exact .const _ (mul_mem h s)
    | var m l _ q => simpa using q.var m l
    | add _ _ p q => simpa [mul_add] using p.add q
  | var m l _ q => simpa using q.var m l
  | add _ _ p q => simpa [add_mul] using p.add q

theorem smul (h : Poly d X) (c : Scalar (Ser (Ser F))) : Poly d fun p => c • X p := by simpa using (const (c • 1)).mul h

theorem sum {X : ι → Points F → Ser (Ser F)} (S : Finset ι) (h : ∀ m, Poly d (X m)) : Poly d fun p => ∑ m ∈ S, X m p :=
  Finset.sum_fn S X ▸ Finset.sum_induction X (Poly d) (fun _ _ => add) (const 0) fun m _ => h m

theorem congr (h : Poly d X) (e : ∀ i < d, p i = q i) : X p = X q := by induction h <;> simp [*]

end Poly

structure Analytic (d : ℕ) (Ω : Set (Points F)) (X : Points F → Ser (Ser F)) : Prop where
  bounded : ∃ r, ∀ p ∈ Ω, X p ∈ Val r
  approx (r : ℝ) : ∃ P, Poly d P ∧ ∀ p ∈ Ω, X p - P p ∈ Val r

namespace Analytic
variable {Ω : Set (Points F)} {B : ℝ}

theorem const (h : Z ∈ series _) : Analytic d Ω fun _ => Z := ⟨(exists_val h).elim fun _ v => ⟨_, fun _ _ => v⟩, fun _ => ⟨_, .const Z, by simp⟩⟩

theorem add : Analytic d Ω X → Analytic d Ω Y → Analytic d Ω fun p => X p + Y p := fun ⟨⟨_, x⟩, h⟩ ⟨⟨_, y⟩, k⟩ =>
  ⟨⟨_, fun p m => Val.add_min (x p m) (y p m)⟩, fun r =>
    let ⟨_, P, u⟩ := h r; let ⟨_, Q, v⟩ := k r; ⟨_, P.add Q, fun p m => by simpa only [add_sub_add_comm] using add_mem (u p m) (v p m)⟩⟩

theorem mul : Analytic d Ω X → Analytic d Ω Y → Analytic d Ω fun p => X p * Y p := fun ⟨⟨a, x⟩, h⟩ ⟨⟨b, y⟩, k⟩ =>
  ⟨⟨_, fun p m => Val.mul (x p m) (y p m)⟩, fun r => by
    obtain ⟨⟨P, i, u⟩, Q, j, v⟩ := And.intro (h (max a (r - b))) (k (r - a))
    refine ⟨_, i.mul j, fun p m => ?_⟩
    rw [show X p * Y p - P p * Q p = (X p - P p) * Y p + (X p - (X p - P p)) * (Y p - Q p) by noncomm_ring]
    exact add_mem (Val.mul_le (u p m) (y p m) (by grind)) (Val.mul_le (Val.sub_min (x p m) (u p m)) (v p m) (by grind))⟩

theorem smul (h : Analytic d Ω X) (c : Scalar (Ser (Ser F))) : Analytic d Ω fun p => c • X p := by simpa using (const (Z := c • 1) (by simp)).mul h

theorem sum {X : ι → Points F → Ser (Ser F)} (S : Finset ι) (h : ∀ m, Analytic d Ω (X m)) : Analytic d Ω fun p => ∑ m ∈ S, X m p :=
  Finset.sum_fn S X ▸ Finset.sum_induction X (Analytic d Ω) (fun _ _ => add) (const (zero_mem _)) fun m _ => h m

variable (lt : i < d) (b : ∀ p ∈ Ω, (p i).n ≤ B)
include b

theorem le_mul (m : p ∈ Ω) (r : ℝ) : -(B * |r|) ≤ (p i).n * r := by nlinarith [b p m, (p i).one_le, neg_abs_le r, abs_nonneg r]

include lt

theorem var (k : ℤ) (h : Analytic d Ω X) : Analytic d Ω fun p => (p i).val ^ k • X p := by
  suffices Analytic d Ω fun p => (p i).val ^ k • 1 by simpa using this.mul h
  exact ⟨⟨_, fun p m => Val.mono (Val.smul Val.one) ((le_mul b m k).trans (by simp [mul_comm]))⟩, fun _ => ⟨_, .var k lt (.const 1), by simp⟩⟩

theorem ev {Θ : Ser (Ser F)} (lt' : l < d) (o : ∀ p ∈ Ω, (p l).n < (p i).n) (h : Θ ∈ plane F) : Analytic d Ω fun p => ev (p i) (p l) Θ := by
  obtain ⟨k, v⟩ := exists_val₂ h
  have w {p} (m : p ∈ Ω) {X} {n : ℕ} (h : X ∈ Val₂ (k + n) k ∨ X ∈ Val₂ k (k + n)) : Dirichlet.ev (p i) (p l) X ∈ Val (n - B * |(k : ℝ)|) := by
    have : ((p l).n + 1 : ℝ) ≤ (p i).n := mod_cast o p m
    obtain h | h := h <;> refine Val.mono (Val₂.eval h (by simpa using o p m) (by simp)) ?_ <;> simp <;>
      nlinarith [le_mul b m k, (p l).one_le, n.cast_nonneg (α := ℝ)]
  refine ⟨⟨_, fun p m => w m (n := 0) (by simpa)⟩, fun r => ?_⟩
  obtain ⟨n, big⟩ := exists_nat_ge (r + B * |(k : ℝ)|)
  obtain ⟨P, x, Q, y, e⟩ := Val₂.split v (k + n)
  refine ⟨_, .sum (.Ico k (k + n)) fun y => .sum (.Ico k (k + n)) fun x => .var x lt (.var (y - x) lt' (.const (C (C (coeff x (coeff y Θ)))))), fun p m => ?_⟩
  push_cast at x y
  convert Val.mono (b := r) (add_mem (w m (.inl x)) (w m (.inr y))) (by linarith) using 1
  rw [← congrArg (Dirichlet.ev (p i) (p l)) e, map_add, map_add, add_assoc, sub_eq_iff_eq_add', add_left_inj]
  simp [Dirichlet.ev, o p m, smul_smul, zpow_sub₀, div_zpow, div_mul_eq_mul_div, mul_div_assoc]

end Analytic

end GaussianFoundations.Laurent.Dirichlet.AnalyticTower
