import GaussianModel.FormsAsCovers.ShtukaSquare.Different.Hall

noncomputable section
namespace FormsAsCovers.Blur
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Topology Submodule
open Grand.Variety (od)
open scoped ENNReal

variable {R 𝔾 : Type} [Sections R] [Group 𝔾] [MulSemiringAction 𝔾 R] {Rel P : Set (ℝ × R)} {a w t T C r : ℝ} {e u m : R}

theorem exists_exchange (J) {F : Set R} (c : F.Countable) : ∃ θ : (consts R)ˣ, ∀ s ∈ F, θ.1 * s = move J s * θ.1 := by
  obtain ⟨g, eq⟩ := Grand.Variety.exists_move_on J c
  obtain ⟨x, sub⟩ := Set.countable_iff_exists_subset_range.1 c
  obtain ⟨θ, m, u, -, e⟩ := CField.swaps_const g ∅ x Set.countable_empty (by simp)
  exact ⟨(Const.isUnit_coe (c := .mk θ m) |>.1 u).unit, fun s k => by obtain ⟨i, rfl⟩ := sub k; exact eq _ k ▸ e i⟩

namespace Space
variable (Y : Space R) {X : Submodule Y.Λ Y.Amb}

theorem span_move {ι : Type} {s : ι → R} {t : ι → ℝ} (J) (le : X ≤ Y.Γ T) (stable : ∀ c ∈ consts R, Y.times c X ≤ X) (h : Y.G X (⨆ i, Y.im (s i) (t i)) = 0) :
    Y.G X (⨆ i, Y.im (move J (s i)) (t i)) = 0 := by
  refine nonpos_iff_eq_zero.1 (le_of_forall_gt_imp_ge_of_dense fun ε p => ?_)
  obtain ⟨S, near⟩ := exists_finset_near Y.G (Y.ne_top le) (h.trans_lt p)
  obtain ⟨θ, eq⟩ := exists_exchange J (Set.countable_range fun i : S => s i)
  refine (Y.G.mono (le_of_eq_of_le ?_ (Y.times_mono (s := θ.1.1) (stable _ θ⁻¹.1.2))) ?_).trans ((Y.G.map_le ..).trans near.le)
  · simp [← times_mul, ← Subring.coe_mul]
  · exact (Y.times_iSup ..).trans_le (iSup_le fun i => le_iSup_of_le i.1 (by rw [← times_mul, eq _ ⟨i, rfl⟩, ← im, im_mul_unit]))

theorem raise (gen : Y.G (Y.Γ (a + T)) (⨆ σ : sec R a, Y.im σ T) = 0) (count : Rel.Countable) (h : Y.G (Y.im m T) (Y.im u T ⊔ Y.ideal Rel w) = 0) :
    Y.G (Y.im m (a + T)) (Y.im u (a + T) ⊔ Y.ideal Rel (a + w)) = 0 := by
  have := count.to_subtype
  obtain ⟨fr, l⟩ := exists_frame (m, u, fun p : Rel => p.1.2)
  have comm {s : R} (l : Lies (Set.range fr) s) (σ : R) : fresh fr 0 σ * s = s * fresh fr 0 σ := (l.of_frame (fresh_apart ..)).comm.eq
  simp only [lies_prod] at l
  replace gen := Y.span_move (copySites fr 0) le_rfl (fun c k => Y.times_le.2 fun _ => Y.const_smul_mem k) gen
  refine Y.G.zero_trans (nonpos_iff_eq_zero.1 ((Y.G.map_le (Y.act m) ..).trans gen.le)) ?_
  rw [Submodule.map_iSup, Y.G.iSup_eq_zero]; intro σ
  obtain ⟨θ, eq⟩ := exists_exchange (copySites fr 0) (Set.countable_singleton σ.1)
  have mem : fresh fr 0 σ.1 ∈ sec R a := by simpa [eq _ rfl, mul_assoc, ← Subring.coe_mul, fresh] using mul_const_mem (const_mul_mem θ.1.2 σ.2) θ⁻¹.1.2
  rw [← times, ← times_mul, ← fresh, ← comm l.1, times_mul]
  refine Y.G.zero_trans (nonpos_iff_eq_zero.1 ((Y.G.map_le ..).trans h.le)) (Y.G.eq_zero ((Y.times_sup ..).trans_le (sup_le_sup ?_ ((Y.times_iSup ..).trans_le (iSup_mono fun p => ?_)))))
  · rw [← times_mul, comm l.2.1]; exact Y.im_mul_le _ mem _
  · rw [← times_mul, comm (l.2.2.apply p), add_sub_assoc]; exact Y.im_mul_le _ mem _

end Space

namespace Geometry
variable {Y : Geometry R} (loose : Y.Loose) (strong : Y.Strong 𝔾) (ample : Y.Ample) (rel : ∀ p ∈ Rel, p.2 ∈ sec R p.1)
include loose strong ample rel

theorem solve_mod (sm : m ∈ sec R w) (h : ∀ δ > 0, Y.G (Y.im m δ) (Y.im u (T + δ) ⊔ Y.ideal Rel (w + δ)) = 0) :
    ∃ b ∈ sec R T, ∀ k : ℕ, Y.G (Y.im (m - u * b) (1 / (k + 1))) (Y.ideal Rel (w + 1 / (k + 1))) = 0 := by
  obtain ⟨v, pv, d, vol⟩ := ample.volume
  have key (δ) (p : 0 < δ) : ∃ x, ∀ t > δ, Y.G (Y.im x t) (Y.Γ (T + t)) ≤ .ofReal (v * t ^ d - v * (t - δ) ^ d) ∧
      Y.G (Y.im (m - u * x) t) (Y.ideal Rel (w + t)) ≤ .ofReal (v * t ^ d - v * (t - δ) ^ d) + .ofReal (δ * (v * t ^ d)) := by
    have pos : 0 < Y.len (Y.Γ δ) := by rw [vol δ p]; positivity
    let f (i : Option Rel) := i.elim u (·.1.2); let a (i : Option Rel) := i.elim (T + δ) (w + δ - ·.1.1)
    obtain ⟨S, near⟩ := exists_finset_near Y.G (A := fun i => Y.im (f i) (a i)) (c := .ofReal (δ * Y.len (Y.Γ δ))) (Y.ne_top (Y.im_le sm δ))
      (by rw [iSup_option]; exact (h δ p).trans_lt (by positivity))
    obtain ⟨τ, sτ, rank, β, sβ, eq⟩ := exists_factor strong pos p.le near.le
    obtain ⟨b, sb, null⟩ : ∃ b ∈ sec R (T + δ), ∀ t, ∀ ξ ∈ Y.Γ (t - δ), (m * τ - u * b) • ξ ∈ Y.ideal Rel (w + t) := by
      refine eq ▸ Finset.sum_induction _ (fun s => ∃ b ∈ sec R (T + δ), ∀ t, ∀ ξ ∈ Y.Γ (t - δ), (s - u * b) • ξ ∈ Y.ideal Rel (w + t))
        (fun _ _ ⟨b, x, h⟩ ⟨c, y, k⟩ => ⟨b + c, add_mem x y, fun t ξ i => by rw [mul_add, add_sub_add_comm, add_smul]; exact add_mem (h t ξ i) (k t ξ i)⟩) ⟨0, by simp⟩ fun
        | ⟨none, i⟩, _ => ⟨_, sβ ⟨_, i⟩, by simp [f]⟩
        | ⟨some q, i⟩, _ => ⟨0, zero_mem _, fun t ξ k => mem_iSup_of_mem q (Y.mem_times.2 ⟨β ⟨_, i⟩ • ξ, ?_, by simp [f, mul_smul]⟩)⟩
      convert Y.smul_mem (sβ ⟨_, i⟩) k using 2; simp [a]; ring
    obtain ⟨_, sσ, σ, rfl⟩ := ample.unit p.le
    obtain ⟨c, const, small, unit⟩ := exists_complete (τ * σ⁻¹.1)
    obtain ⟨τ', e⟩ := unit.mul σ.isUnit
    rw [add_mul, σ.inv_mul_cancel_right] at e
    refine ⟨b * τ'⁻¹.1, fun t l => ?_⟩
    have le : Y.im τ' (t - δ) ≤ Y.Γ t := by simpa [e] using Y.im_le (add_mem sτ (const_mul_mem const sσ)) (t - δ)
    have onto (s : R) : Y.G (Y.im s t) (Y.im (s * τ') (t - δ)) ≤ .ofReal (v * t ^ d - v * (t - δ) ^ d) := by
      rw [← vol t (p.trans l), ← vol _ (sub_pos.2 l), ← Y.len_times τ'.isUnit (Y.Γ (t - δ)), ← Y.len_quot le, ENNReal.ofReal_toReal (Y.ne_top le_rfl)]
      exact (Y.G.anti_right (Y.times_mul s τ' _).ge).trans (Y.G.map_le ..)
    refine ⟨(Y.G.anti_right (by simpa using Y.im_le sb (t - δ))).trans (onto _), (Y.G.triangle ..).trans (add_le_add (onto _) ?_)⟩
    refine (Y.G.mono_left (X' := Y.ideal Rel (w + t) ⊔ Y.times m (Y.im c t)) (Y.times_le.2 fun ξ k => ?_)).trans ?_
    · rw [sub_mul, mul_assoc, τ'.inv_mul_cancel_right, e, mul_add, add_sub_right_comm, add_smul, mul_smul, mul_smul]
      exact add_mem_sup (null t ξ k) ⟨_, ⟨σ.1 • ξ, by simpa using Y.smul_mem sσ k, rfl⟩, rfl⟩
    have : ‖τ‖ ≤ ‖τ * σ⁻¹.1‖ := by simpa using rank_mul_le_left (τ * σ⁻¹.1) σ
    rw [Y.G.self_sup]
    refine (Y.G.anti_right (by simp)).trans ((Y.G.map_le _ _ ⊥).trans ((ENNReal.ofReal_toReal (Y.ne_top (Y.im_le (const_mem const) t))).ge.trans (ENNReal.ofReal_le_ofReal ?_)))
    exact (Y.len_const const t).trans_le (vol t (p.trans l) ▸ mul_le_mul_of_nonneg_right (by linarith) (Y.len_nonneg _))
  choose x key using fun n : ℕ => key _ (Nat.one_div_pos_of_nat (n := n))
  have late {t ε : ℝ} (p : 0 < t) (q : 0 < ε) : ∀ᶠ n in atTop, Y.G (Y.im (x n) t) (Y.Γ (T + t)) ≤ .ofReal ε ∧ Y.G (Y.im (m - u * x n) t) (Y.ideal Rel (w + t)) ≤ .ofReal ε := by
    have c : Continuous fun δ => ENNReal.ofReal (v * t ^ d - v * (t - δ) ^ d) + .ofReal (δ * (v * t ^ d)) := by have := ENNReal.continuous_ofReal; fun_prop
    exact (tendsto_one_div_add_atTop_nhds_zero_nat.eventually ((eventually_lt_nhds p).and ((c.tendsto 0).eventually_le_const (u := .ofReal ε) (by simpa)))).mono fun n l =>
      ⟨(key n t l.1).1.trans (le_self_add.trans l.2), (key n t l.1).2.trans l.2⟩
  obtain ⟨L, mem, null, add, mul, cm, cu, zero⟩ := ((loose.lim_mem fun t p ε q => (late p q).mono fun _ => And.left).and <| (eventually_countable_forall.2 fun k : ℕ =>
    loose.lim_ideal rel (x := fun n => m - u * x n) (y := fun _ => 0) (T := 0) le_rfl fun ε q => (late (Nat.one_div_pos_of_nat (n := k)) q).mono fun _ l =>
      (Y.G.anti_right le_sup_right).trans ((zero_add ε).symm ▸ l.2)).and <| (Y.lim_add (fun _ => m) ((fun _ => -u) * x)).and <| (Y.lim_mul (fun _ => -u) x).and <|
    (Y.lim_const m).and ((Y.lim_const (-u)).and (Y.lim_const 0))).exists
  rw [mul, cm, cu] at add
  simp only [Pi.add_def, Pi.mul_def, neg_mul, ← sub_eq_add_neg] at add
  exact ⟨_, mem, fun k => by simpa [add, zero] using null k⟩

end Geometry

end FormsAsCovers.Blur
