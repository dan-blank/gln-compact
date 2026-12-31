import GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.Closure

noncomputable section

namespace FormsAsCovers.Summit.Weak
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over Matrix Summit.Near
open GaussianFoundations.TestsBoundedBy (odd spare)
open scoped ENNReal

variable {P F α β : Type} [Divisors P] [OpField F] [Fintype α] [Fintype β] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {a b c u Q : Deg H} {G : Degrees H}
  {θ η t : ℝ} {s : Y.Ring}

local notation "𝐡" => Tests.Space.polar H

section
variable {U V : Submodule Fᵐᵒᵖ (α → F)}

variable (U) in
def length : ℝ := (Rk U ⊥).toReal

theorem length_mono (l : U ≤ V) : length U ≤ length V := ENNReal.toReal_mono (Rk.ne_top _ _) (Rk.mono_left l)

theorem Rk_eq_sub (l : U ≤ V) : Rk V U = .ofReal (length V - length U) := by
  rw [length, ← Rk.add_of_le l bot_le, ENNReal.toReal_add (Rk.ne_top _ _) (Rk.ne_top _ _), length, add_sub_cancel_right, ENNReal.ofReal_toReal (Rk.ne_top _ _)]

theorem exists_near_iInf {U : ℕ → Submodule Fᵐᵒᵖ (α → F)} (s : ∀ n, Saturated (U n)) (anti : Antitone U) (p : 0 < η) : ∃ n, length (U n) ≤ length (⨅ n, U n) + η := by
  by_contra! no
  refine (ENNReal.lt_add_right (Rk.ne_top ⊤ (⨅ n, U n)) (ENNReal.ofReal_pos.2 p).ne').not_ge ((add_le_add (QuaternionForms.Global.rk_iInf s anti ⊤) le_rfl).trans ?_)
  rw [ENNReal.iSup_add]
  exact iSup_le fun n => (add_le_add le_rfl ((ENNReal.ofReal_le_ofReal (by linarith [no n])).trans (Rk_eq_sub (iInf_le U n)).ge)).trans (Rk.add_of_le le_top (iInf_le U n)).le

variable (U) in
def Invariant : Prop := ∀ g : 𝔖, ∀ v ∈ U, spare g • v ∈ U

variable {M : Matrix β α F} (o : ∀ i j, Lies (.range odd) (M i j))

include o in
theorem Invariant.map (h : Invariant U) : Invariant (U.map (Mx.lin M)) := fun g _ ⟨v, m, e⟩ => ⟨_, h g v m, (spare_mulVec g o v).trans (congrArg _ e)⟩

include o in
theorem Invariant.img : Invariant (Mx.img M) := fun g _ ⟨v, e⟩ => ⟨_, (spare_mulVec g o v).trans (congrArg _ e)⟩

include o in
theorem Invariant.comap {U : Submodule Fᵐᵒᵖ (β → F)} (h : Invariant U) : Invariant (U.comap (Mx.lin M)) := fun g v m => (congrArg (· ∈ U) (spare_mulVec g o v)).mpr (h g _ m)

end

namespace Rows
variable {n : Deg H → ℕ} (R : Rows F G n Y.all.sec) (Z : ∀ a, Submodule Fᵐᵒᵖ (Fin (n a) → F))

def before (u a : Deg H) : Submodule Fᵐᵒᵖ (Fin (n a) → F) := Mx.img (R.act a a 1) ⊓ (Z (a + u)).comap (Mx.lin (R.act a _ 1))

def trim (Q : Deg H) (t : ℝ) (a : Deg H) : Submodule Fᵐᵒᵖ (Fin (n a) → F) := ⨅ θ : {θ // max t 0 < θ}, R.before Z (θ.1 • Q) a

variable {R Z}

theorem mem_trim {v} (p : 0 ≤ t) : v ∈ R.trim Z Q t a ↔ v ∈ Mx.img (R.act a a 1) ∧ ∀ ⦃θ b⦄, t < θ → b = a + θ • Q → R.act a b 1 *ᵥ v ∈ Z b := (Submodule.mem_iInf _).trans
  ⟨fun h => ⟨(h ⟨_, lt_add_one _⟩).1, fun θ _ l e => e ▸ (h ⟨θ, by rwa [max_eq_left p]⟩).2⟩, fun h θ => ⟨h.1, h.2 (max_lt_iff.1 θ.2).1 rfl⟩⟩

theorem saturated_before (s : ∀ a, Saturated (Z a)) : Saturated (R.before Z u a) := (saturated_iff_fg.2 (Mx.fg_img _)).inf ((s _).comap _)

theorem mulVec_mul {s t} (g : G a → G c → G b) (m : s ∈ Y.all.sec ↑(b - a)) (k : t ∈ Y.all.sec ↑(c - b)) (v) : R.act b c t *ᵥ R.act a b s *ᵥ v = R.act a c (t * s) *ᵥ v := by
  rw [mulVec_mulVec, R.mul' g m k]

variable (k : R.Keeps Z) (cv : ∀ {a}, G a → IsConvex a.1) (big : X.IsBig Q)

include big in
theorem one_mem (p : 0 ≤ θ) (e : b = a + θ • Q) : 1 ∈ Y.all.sec ↑(b - a) := e ▸ mem_step (u := θ • Q) (Y.all.one (smul_nonneg p big.nonneg)) a

include big in
theorem one_one (p : 0 ≤ θ) (q : 0 ≤ t) (e : c = a + θ • Q + t • Q) (v) : R.act _ c 1 *ᵥ R.act a (a + θ • Q) 1 *ᵥ v = R.act a c 1 *ᵥ v := by
  rw [mulVec_mul (fun g _ => G.add (v := θ • Q) g (Divisors.smul_mem p big.convex)) (one_mem big p rfl) (one_mem big q e), _root_.mul_one]

include k cv

theorem Keeps.all (m : s ∈ Y.all.sec ↑(b - a)) {v} (h : v ∈ Z a) : R.act a b s *ᵥ v ∈ Z b := by
  by_cases g : G a ∧ G b
  exacts [k.mem (cv g.1) (cv g.2) m h, by simp [R.off s g]]

include big

theorem Keeps.trim (p : 0 ≤ t) : R.Keeps (R.trim Z Q t) := ⟨fun {a _} _ m => by obtain ⟨v, rfl⟩ := ((mem_trim p).1 m).1; simp [R.mul_one (R.one a)],
  fun {a b s v} _ _ m h => (mem_trim p).2 ⟨⟨R.act a b s *ᵥ v, by simp [R.one_mul m]⟩, fun θ _ l e => by
    subst e
    by_cases g : G b; swap; simp [R.off s (g ·.2)]
    have z := p.trans l.le
    have := k.all cv (mem_shift m (θ • Q)) (((mem_trim p).1 h).2 l rfl)
    rw [mulVec_mul (fun g _ => G.add (v := θ • Q) g (Divisors.smul_mem z big.convex)) (one_mem big z rfl) (mem_shift m _), _root_.mul_one] at this
    rwa [mulVec_mul (fun _ _ => g) m (one_mem big z rfl), _root_.one_mul]⟩⟩

theorem Keeps.right (s : ∀ a, Saturated (Z a)) (p : 0 < η) : ∀ᶠ θ in 𝓝[>] t, length (R.trim Z Q θ a) ≤ length (R.trim Z Q t a) + η := by
  have mono {θ t : ℝ} (z : 0 ≤ θ) (l : θ ≤ t) : R.before Z (θ • Q) a ≤ R.before Z (t • Q) a := fun v m =>
    have e : a + t • Q = a + θ • Q + (t - θ) • Q := by module
    ⟨m.1, (congrArg (· ∈ Z _) (one_one big z (sub_nonneg.2 l) e v)).mp (k.all cv (one_mem big (sub_nonneg.2 l) e) m.2)⟩
  obtain ⟨n, l⟩ := exists_near_iInf (U := fun n => R.before Z ((max t 0 + 1 / (n + 1)) • Q) a) (fun _ => saturated_before s) (fun _ _ l => mono (by positivity) (by gcongr)) p
  have z := lt_add_of_pos_right (max t 0) (Nat.one_div_pos_of_nat (n := n))
  filter_upwards [Ioo_mem_nhdsGT (max_lt_iff.1 z).1] with θ m
  have le : R.trim Z Q θ a ≤ R.before Z ((max t 0 + 1 / (n + 1)) • Q) a := fun _ h => (Submodule.mem_iInf _).1 h ⟨max t 0 + 1 / (n + 1), max_lt m.2 (max_lt_iff.1 z).2⟩
  refine (length_mono le).trans (l.trans (add_le_add (length_mono (V := R.trim Z Q t a) (le_iInf fun x => ?_)) le_rfl))
  obtain ⟨n, l⟩ := exists_nat_one_div_lt (sub_pos.2 x.2)
  exact iInf_le_of_le n (mono (by positivity) (by linarith))

end Rows

namespace Action
variable [Consts Y.C F] {A : Action G (emb Y.C F)} {Z : ∀ a, Submodule Fᵐᵒᵖ (Fin (A.n a) → F)}

variable (A Z) in
structure IsSub : Prop where
  keeps : A.R.Keeps Z
  saturated (a : Deg H) : Saturated (Z a)
  invariant (a : Deg H) : Invariant (Z a)

variable (k : A.IsSub Z) (cv : ∀ {a}, G a → IsConvex a.1) (big : X.IsBig Q) (p : 0 < t)
include k cv big p

theorem IsSub.trim : A.IsSub (A.R.trim Z Q t) := ⟨k.1.trim cv big p.le, fun _ => .iInf fun _ => Rows.saturated_before k.2, fun a g v m => (Submodule.mem_iInf _).2 fun θ =>
  have m := (Submodule.mem_iInf _).1 m θ
  ⟨Invariant.img (A.odd_one (A.R.one a)) g v m.1, (k.3 _).comap (A.odd_one (Rows.one_mem big (max_lt_iff.1 θ.2).2.le rfl)) g v m.2⟩⟩

end Action

end FormsAsCovers.Summit.Weak
