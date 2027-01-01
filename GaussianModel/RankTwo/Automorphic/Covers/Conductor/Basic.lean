import GaussianModel.RankTwo.Automorphic.Covers.Conductor.LogarithmicDerivative
import GaussianModel.RankTwo.Automorphic.Defs
import GaussianModel.RankTwo.Automorphic.Covers.LocalFactors.HeckeCharacter

noncomputable section
namespace Automorphic.Conductor
open Complex Filter Topology Set MeasureTheory NumberField ComplexConjugate GaussianFoundations.Zeros.LFun GaussianFoundations.Motives.Conductors Local Module
variable {F G : Type} [Field F] [NumberField F] [Group G] [TopologicalSpace G] [MeasurableSpace G] {W : Weil F G} {d : ℕ} {f χ χ' : G → ℂ}
  {ψ φ : Hecke F} {𝔮 : Place F} {B : ℝ}

theorem symmetric_conj {Λ} (h : Λ ∈ symmetric) : conj ∘ Λ ∘ conj ∈ symmetric := by
  obtain ⟨d, n, ε, e⟩ := h
  exact ⟨fun s => by simpa using (d (conj s)).conj_conj, by simpa [map_ofNat], conj ε, fun s => by simp [e (conj s)]⟩

theorem hasScale_star {a c} (h : HasScale a c) : HasScale (star a) (conj c) := by
  obtain ⟨m, b, Λ, h, P, k, A, e⟩ := h
  refine ⟨continuous_star.measurable.comp m, by simpa, _, symmetric_conj h, _, symmetric_conj k, conj A, fun s l => ?_⟩
  have : conj (logLocalFactorProduct a (conj s)) = logLocalFactorProduct (star a) s := by
    rw [logLocalFactorProduct, map_add, LSeries, conj_tsum, arch, ← integral_conj]
    refine congr_arg₂ _ (tsum_congr fun n => ?_) (by simp [arch, k0, ← exp_conj, map_ofNat])
    have := conj_cpow n s (by simp [Real.pi_ne_zero.symm])
    rw [map_natCast] at this
    simp only [LSeries.term, apply_ite conj, map_zero, map_div₀, ← this, logCoeff, map_mul, conj_ofReal]; rfl
  simp [e (conj s) l, ← exp_conj, this]

variable (W) in
theorem conductor_star (h : IsChar d f) (y : ℝ) : W.conductor (star f) y = W.conductor f y := by
  have has {f} (h : IsChar d f) : HasScale (W.terms f) (W.scale f) := by
    obtain ⟨Λ, c⟩ := W.completed h
    exact ⟨c.measurable, ⟨_, W.norm_terms_le h.norm_le⟩, Λ, ⟨c.entire, c.eq 2 (by simp) ▸ mul_ne_zero (poles_mem _).2.1 (exp_ne_zero _),
      c.symm.imp fun _ => And.right⟩, _, poles_mem _, 0, by simpa only [add_zero] using! c.eq⟩
  have e : W.terms (star f) = star (W.terms f) := funext fun _ => integral_conj
  refine congr_arg₂ (· + ·) ((has h.star).rigid (hasScale_star (has h)) (by simp [e])).2.2 ?_
  rw [← conj_re, arch, ← integral_conj]; simp [e, arch, k1, ← exp_conj, map_ofNat]

variable (W) in
theorem measurable_terms (h : IsChar d f) : Measurable (W.terms f) := (W.completed h).choose_spec.measurable

variable (W) in
theorem abs_conductor_sub (h : IsChar d f) {s : ℂ} {R : ℝ} (p : 1 / 2 ≤ s.re) (two : 2 ≤ R) (le : ‖s‖ ≤ R) :
    |W.conductor f s - W.scale f| ≤ 36 * (d * finrank ℚ F) * Real.log R := by
  grw [LGroup.conductor, add_sub_cancel_left, abs_re_le_norm, norm_arch_le_mul_log (measurable_terms W h) (W.norm_terms_le h.norm_le) p two le]

theorem matches_star (h : W.Matches χ ψ) : W.Matches (star χ) ψ⁻¹ := ⟨h.1.star, h.2.mono fun _ e => congr_arg conj e⟩

variable (W) in
theorem matches_trivial : W.Matches 1 1 := ⟨isChar_one, .of_forall fun v => (GaussianFoundations.Statement.Hecke.one_χ v.ne_bot).symm⟩

variable (W) in
theorem matches_power (τ : ℝ) : W.Matches (fun g => exp (τ * W.pos g * I)) (.power τ ⊤ top_ne_bot) := by
  have := W.continuous_pos
  refine ⟨isChar_one_iff.2 ⟨by fun_prop, by simp [norm_exp], by simp [W.pos_mul, mul_add, add_mul, exp_add]⟩, .of_forall fun v => ?_⟩
  rw [GaussianFoundations.Statement.Hecke.power_χ, ite_eq_left ⟨v.ne_bot, GaussianFoundations.Statement.Hecke.coprime_top _⟩]
  exact .trans (by simp only [W.pos_Fr]; ring_nf) (GaussianFoundations.Statement.Hecke.ofReal_cpow_eq (pnorm_pos v) _).symm

variable (W) in
def Twist (𝔮 : Place F) (B : ℝ) (χ : G → ℂ) : Prop := ∃ ψ, Admissible 𝔮 B ψ ∧ W.Matches χ ψ

variable [W.HasLocal]

variable (W) in
theorem exists_hecke_le : ∃ C ≥ (0 : ℝ), ∀ {χ ψ} {R y : ℝ}, W.Matches χ ψ → ψ.Primitive → Within ψ R → 2 ≤ R → 4 ≤ y →
    |W.conductor χ y - W.conductor 1 y - Real.log ψ.𝔪.absNorm / 2| ≤ C * min (R / y) (Real.log (y * R)) := by
  obtain ⟨C, C0, h⟩ := exists_gamma_le F
  refine ⟨C, C0, fun {χ ψ R y} m p w two four => le_trans (le_of_eq ?_) ((abs_re_le_norm _).trans (h ψ R y two four w))⟩
  have y0 : 0 < (y : ℂ).re := four_pos.trans_le four
  have e (ψ : Hecke F) : Real.log ψ.level = Real.log (discr F).natAbs + Real.log ψ.𝔪.absNorm := by
    rw [GaussianFoundations.Statement.Hecke.level, Nat.cast_mul, Real.log_mul (by simp [discr_ne_zero]) (mod_cast ψ.absNorm_pos.ne')]
  rw [Weil.HasLocal.conductor_eq m p y0, Weil.HasLocal.conductor_eq (matches_trivial W) (GaussianFoundations.Statement.Hecke.primitive_of_top _ rfl) y0, e, e]
  congr 1; simp; ring

end Automorphic.Conductor
