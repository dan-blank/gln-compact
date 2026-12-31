import GaussianModel.FiniteCovers.Entropy.LeadingDigits.Offset

noncomputable section
namespace FiniteCoverTheory.Entropy.Offset
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Function Rules Filter ProbabilityTheory MeasureTheory
open scoped BigOperators

variable {L : Lin} [World L] {C : Constants L} {G : Gauss C} {Ω : Type} {α : Type*} {r : Reg} {M : Model G Ω} {P : Model G (Ω × ZMod r.1)}

structure Fresh (M : Model G Ω) (P : Model G (Ω × ZMod r.1)) : Prop where
  fst : P.restrict .fst = M
  snd : P.restrict .snd = spare G r
  within : ∃ T, M.Within T ∧ Disjoint T {r}

theorem eventually_fresh (M : Model G Ω) : ∀ᶠ n in atTop, ∃ P, Fresh (r := reg n) M P := by
  obtain ⟨T, w⟩ := M.exists_within
  filter_upwards [avoids T] with n a
  have D : Disjoint T {reg n} := by simpa
  obtain ⟨P, a, b⟩ := w.exists_prod (N := spare G _) ⟨depends_dial _, acts_dial _⟩ D
  exact ⟨P, a, b, T, w, D⟩

def digit (B : ℕ) (r : Reg) (x : Ω → UnitAddCircle) (p : Ω × ZMod r.1) := Digit.lead B (x p.1 + ZMod.toAddCircle p.2)

theorem given_digit_le [Fintype Ω] (B) [NeZero B] (x : Ω → UnitAddCircle) : given (digit B r x) Prod.snd ≤ Real.logb 2 B := by
  grw [given_le_ent, ent_le_card, Nat.card_zmod]

namespace Fresh
variable (h : Fresh M P) (B : ℕ) (x : Ω → UnitAddCircle) (k : Ω → α)
include h

theorem nearest : Nearest C (G.sitesOf ({r} : Finset Reg)) (P.flag Prod.snd) (P.flag fun p => (digit B r x p, p.2))
    (cut G B r fun s => x (M.lens.get s)) := by
  have g s : P.lens.get s = (M.lens.get s, (dial r).get s) := Prod.ext congr(($h.fst).lens.get s) congr(($h.snd).lens.get s)
  rw [show P.flag Prod.snd = reading G (part {r}) from reading_congr_of_iff G (by simp [g, dial_iff]),
    show P.flag _ = seen G {r} fun s => Digit.lead B (x (M.lens.get s) + offset r s) from reading_congr_of_iff G (by simp [g, dial_iff, digit, offset])]
  apply Offset.nearest

theorem flag_eq : M.flag k = P.flag fun p => k p.1 := h.fst ▸ rfl

theorem off_flag : (M.flag k).In (Off C (G.sitesOf ({r} : Finset Reg))) := let ⟨_, w, D⟩ := h.within; reading_in_off_of_disjoint G (depends_map w.get k) D

theorem off_total (t) : (M.total t).In (Off C (G.sitesOf ({r} : Finset Reg))) :=
  let ⟨_, w, D⟩ := h.within; fun u => ⟨M.const_total t u, On.compl (M.sited_total w.get w.set t u) (apart G D.symm)⟩

theorem flag_add : M.flag k + P.flag Prod.snd = P.flag fun p => (k p.1, p.2) := by
  have := M.fintype; rw [h.flag_eq]; exact P.flag_add_of_info (info_fst_snd k id)

theorem mean_cut : (cut G B r fun s => x (M.lens.get s)).mean = 0 := by simpa using (h.nearest B x).mean_eq.symm

theorem le_pair {w : L.SubspaceFlag} (m : w.In (Off C (G.sitesOf ({r} : Finset Reg)))) :
    pair (P.flag fun p => (digit B r x p, p.2)) w ≤ pair (cut G B r fun s => x (M.lens.get s)) w := by
  have n := h.nearest B x
  simpa [(factors_off C _).pair_add_left n.off n.on m] using n.le_pair m

theorem norm_cut [NeZero B] : ‖cut G B r fun s => x (M.lens.get s)‖ ≤ √(Real.logb 2 B) := by
  have n := h.nearest B x; have := M.fintype
  grw [← given_digit_le (r := r) B x, ← P.d2_flag_pair_right, d2_comm]
  simpa using n.d2_le (.self n.on (factors_off ..).left.zero)

theorem cut_near : d2 (cut G B r fun s => x (M.lens.get s)) (M.flag fun ω => Digit.lead B (x ω)) ≤ 2 := by
  have n := h.nearest B x; have := M.fintype
  have c := (ent_le_of_mem fun p : Ω × ZMod r.1 => SlidingFunctions.Projection.carry_mem B (x p.1) (ZMod.toAddCircle p.2)).trans
    (Real.logb_le_logb_of_le (y := 2) one_lt_two (by simp) (mod_cast Finset.card_le_two))
  grw [n.d2_le (.self n.on (h.off_flag _)), h.flag_add, P.d2_flag_le_gap, (gap_le_of_carry _ fun p q e => ?_).trans (mul_le_mul_of_nonneg_left c zero_le_two)]
  · simp
  simp only [Prod.mk.injEq, digit]; exact and_congr_left fun i => by rw [i] at e ⊢; grind

end Fresh
end FiniteCoverTheory.Entropy.Offset
