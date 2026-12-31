import GaussianModel.MaassForms.TwoLegs.Frobenius.InducedRepresentation
import GaussianModel.MaassForms.TwoLegs.Frobenius.QuadraticEulerFactors
import GaussianModel.Foundations.Motives.Conductors.CrossingMeasures
import GaussianModel.Foundations.Motives.Crossings.InertiaFrobenius

noncomputable section
namespace Maass.Legs.Frobenius
open GaussianFoundations GaussianFoundations.Integers Filter Topology MeasureTheory NumberField ComplexConjugate
open GaussianFoundations.Ideles (U pos Place pnorm primeClass)
open GaussianFoundations.Cross (classes)
open GaussianFoundations.Motives.Conductors (slice slice_univ exists_terms exists_completes completes_product vonMangoldt_pow)

variable {F : Type} [Field F] [NumberField F] {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {ℓ p j M : ℕ}
  {A : Artin F N ℓ} {χ : Cl F →ₜ* Circle} {z w g : Z} {c : Cl F} {H : Subgroup Z} {κ : Measure Z} {t : ℝ} {𝔭 𝔮 : Place F}

theorem conj_mem_classes (m : z ∈ classes H t) (g : Z) : g * z * g⁻¹ ∈ classes H t := by
  obtain ⟨a, u, m, e, rfl⟩ := m
  exact ⟨g * a, u, m, e, by group⟩

theorem exists_conj_pow (a : z ∈ classes H t) (b : w ∈ classes H (j * t)) : ∃ g, ∃ i ∈ classes H 0, w = g * z ^ j * g⁻¹ * i := by
  obtain ⟨a, θ, m, e, rfl⟩ := a; obtain ⟨b, u, k, f, rfl⟩ := b
  exact ⟨b * a⁻¹, _, ⟨b, (θ ^ j)⁻¹ * u, mul_mem (inv_mem (pow_mem m j)) k, by simp [e, f], rfl⟩, by rw [conj_pow]; group⟩

variable (N) in
structure Decomposes (κ : Measure Z) (p : ℕ) (H : Subgroup Z) : Prop where
  fills : ∀ j > (0 : ℕ), ∀ᵐ z ∂slice κ p j, z ∈ classes H (j * Real.log p)
  periods (v : L.Place) : (¬∀ t, ∃ u ∈ N.act.periods v, Z.pos u = t) → ∀ z ∈ N.act.periods v, Z.pos z = Real.log p → z ∈ classes H (Real.log p)

variable (N) in
structure Setting (κ : Measure Z) : Prop where
  zeros : ∃ (𝓔 : Zeros.Energy Z) (S : Zeros.Spectrum Z), 𝓔.Crosses κ ∧ S.Gives 𝓔 ∧ S.Integral
  full : Zeros.Full κ
  small : ∀ V ∈ 𝓝 (1 : Z), ∀ᶠ p : ℕ in atTop, p.Prime → ∃ H, Decomposes N κ p H ∧ ∀ u ∈ H, Z.pos u = 0 → u ∈ V

namespace Setting
variable (s : Setting N κ)
include s

variable (A) in
theorem unramified (n : M ≠ 0) : ∀ᶠ p : ℕ in atTop, p.Prime → ∃ H, Decomposes N κ p H ∧ ∀ i ∈ classes H 0, ∃ c ∈ U F M, (i, c) ∈ A.rel := by
  obtain ⟨V, nhds, small⟩ := exists_small A n
  obtain ⟨r, pos, sub⟩ := Metric.mem_nhds_iff.1 nhds
  refine (s.small _ (Metric.ball_mem_nhds 1 pos)).mono fun p h hp => (h hp).imp fun H => And.imp_right fun near i ⟨g, u, m, z, e⟩ =>
    small _ (Subgroup.forall_mem_zpowers.2 fun k => sub ?_) i (Subgroup.mem_zpowers i)
  rw [← e, conj_zpow, Metric.mem_ball, Crossings.dist_conj]
  exact near _ (zpow_mem m k) (by simp [z])

theorem finite (hp : p.Prime) (pos : 0 < j) : IsFiniteMeasure (slice κ p j) := ⟨by simp [slice_univ s.full hp pos]⟩

theorem integrable {E : Type} [NormedAddCommGroup E] {f : Z → E} (hp : p.Prime) (c : Continuous f) : Integrable f (slice κ p 1) := by
  have := s.finite hp one_pos
  obtain ⟨C, le⟩ := (Crossings.isCompact_level (Z := Z) ((1 : ℕ) * Real.log p)).exists_bound_of_continuousOn c.continuousOn
  exact .of_bound c.aestronglyMeasurable C (ae_restrict_of_forall_mem (Crossings.measurableSet_level _) le)

theorem eq_zero {f : Z → ℂ} (hp : p.Prime) (c : Continuous f) (n : ∀ z, 0 ≤ (f z).re) (e : ∫ z, f z ∂slice κ p 1 = 0) (m : z ∈ (slice κ p 1).support) :
    (f z).re = 0 :=
  Measure.support_subset_of_isClosed (t := {z | (f z).re = 0}) (isClosed_eq (by fun_prop) continuous_const)
    ((integral_eq_zero_iff_of_nonneg n (s.integrable hp (by fun_prop))).1 ((integral_re (s.integrable hp c)).trans (by simp [e]))) m

variable (two : Module.finrank ℚ F = 2)
include two

theorem large (h : Adapted A χ) {ψ : Statement.Hecke F} (same : ∀ᶠ v : Place F in cofinite, ψ.χ v.asIdeal = χ (primeClass v)) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j > 0, ∀ᵐ z ∂slice κ p j, Real.log p * ind A (χ ·) z = ψ.mangoldt (p ^ j) := by
  obtain ⟨M, n, triv⟩ := Ideles.exists_U_le_ker χ
  filter_upwards [s.unramified A n, eventually_above (same.and (A.frob n)), eventually_splits two] with p dec frob cases hp j pos
  obtain ⟨H, dec, tame⟩ := dec hp
  replace frob {𝔭 : Place F} {f : ℕ} (nz : f ≠ 0) (e : pnorm 𝔭 = p ^ f) : ψ.χ 𝔭.asIdeal = χ (primeClass 𝔭) ∧
      ∃ z ∈ classes H (Real.log p), (z ∈ A.group ↔ f = 1) ∧ ∃ u ∈ U F M, (z ^ f, primeClass 𝔭 * u) ∈ A.rel := by
    obtain ⟨same, q, k, v, e', moves, z, m, pos, r⟩ := frob 𝔭 (e ▸ Nat.le_self_pow nz p)
    obtain rfl : p = q := (Nat.prime_dvd_prime_iff_eq hp q.2).1 (hp.dvd_of_dvd_pow (n := k) (e' ▸ e ▸ dvd_pow_self p nz))
    obtain rfl : f = k := Nat.pow_right_injective hp.two_le (e.symm.trans e')
    exact ⟨same, z, dec.periods v moves z m pos, r⟩
  suffices ∃ z ∈ classes H (Real.log p), Real.log p * ind A (χ ·) (z ^ j) = ψ.mangoldt (p ^ j) by
    obtain ⟨z, m, e⟩ := this
    filter_upwards [dec.fills j pos] with w mw
    obtain ⟨g, i, k, rfl⟩ := exists_conj_pow m mw
    rwa [h.ind_mul fun g => (tame _ (conj_mem_classes k g)).imp fun c r => ⟨r.2, triv c r.1⟩, h.ind_conj]
  obtain ⟨𝔭, 𝔮, ne, a, b⟩ | ⟨𝔭, a⟩ := cases hp
  · obtain ⟨e, z, m, -, u, mu, r⟩ := frob one_ne_zero (a.trans (pow_one p).symm)
    obtain ⟨e', z', m', -, u', mu', r'⟩ := frob one_ne_zero (b.trans (pow_one p).symm)
    obtain ⟨g, i, k, rfl⟩ := exists_conj_pow (j := 1) (w := z') m (by simpa)
    obtain ⟨c, mc, k⟩ := tame i k
    rw [pow_one] at r
    replace r' : (g * z * g⁻¹, primeClass 𝔮 * u' / c) ∈ A.rel := by simpa using div_mem r' k
    have out : g ∉ A.group := fun m => one_ne_zero (Ideles.independent (N := 1) (m := 1) (n := 1) ne (by
      convert mul_mem (units_le (div_mem_units A (rel_conj A m r) r')) (Ideles.U_le (one_dvd M) (div_mem (div_mem mu' mc) mu)) using 1
      rw [mul_div_assoc _ u', mul_div_mul_comm, mul_assoc, div_mul_div_cancel, div_self', mul_one, zpow_one, zpow_one])).1
    refine ⟨z, m, ?_⟩
    rw [mangoldt_split two hp ψ pos ne a b, h.ind_eq (z := z ^ j) (c := (primeClass 𝔭 * u) ^ j) (c' := (primeClass 𝔮 * u' / c) ^ j) out (pow_mem r j)
      (by rw [← conj_pow]; exact pow_mem r' j)]
    simp [e, e', triv _ mu, triv _ mu', triv _ mc]
  · obtain ⟨e, z, m, out, u, mu, r⟩ := frob two_ne_zero a
    replace out : z ∉ A.group := by simp [out]
    refine ⟨z, m, ?_⟩
    have r k : (z ^ (2 * k), (primeClass 𝔭 * u) ^ k) ∈ A.rel := by rw [pow_mul]; exact pow_mem r k
    rw [mangoldt_inert two hp ψ pos a]
    obtain ⟨k, rfl | rfl⟩ := j.even_or_odd'
    · rw [h.ind_eq out (r k) (by rw [(Commute.self_pow z _).eq, mul_inv_cancel_right]; exact r k), ← two_mul]
      simp [e, triv _ mu]
    · rw [ind_off A _ (by simp [pow_succ, mul_mem_group, out, A.mem_group.2 ⟨_, r k⟩])]; simp

variable [Zeros.Riemann] (hp : p.Prime) (ne : 𝔭 ≠ 𝔮) (a : pnorm 𝔭 = p) (b : pnorm 𝔮 = p)
include hp ne a b

end Setting
end Maass.Legs.Frobenius
