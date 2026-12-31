import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part02

noncomputable section
namespace ProPGrothendieck.CurveTowers.R
open IntermediateField Polynomial ProPGrothendieck.AbsoluteGenusZero IsUltrametricDist
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (Qb p)} {E b n d c i M : ℕ} {ϖ β β₀ : Qb p} {S Ψ a : (Qb p)[X]} {R : Set (Qb p)} {γ : ℝ} {t : ℕ → Qb p}

theorem prime_rpow_neg_le_rpow_neg_iff {x y : ℝ} : (p : ℝ) ^ (-x) ≤ (p : ℝ) ^ (-y) ↔ y ≤ x := by
  rw [Real.rpow_le_rpow_left_iff (by exact_mod_cast hp.out.one_lt), neg_le_neg_iff]

theorem prime_rpow_neg_lt_rpow_neg_iff {x y : ℝ} : (p : ℝ) ^ (-x) < (p : ℝ) ^ (-y) ↔ y < x := lt_iff_lt_of_le_iff_le prime_rpow_neg_le_rpow_neg_iff

theorem c2_r1 {x : ℝ} : (p : ℝ) ^ (-x) < 1 ↔ 0 < x := by simpa using prime_rpow_neg_lt_rpow_neg_iff (p := p) (x := x) (y := 0)

omit hp in
theorem prime_rpow_neg_pow (x : ℝ) (m : ℕ) : ((p : ℝ) ^ (-x)) ^ m = (p : ℝ) ^ (-(m * x)) := by
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg p)]; congr 1; ring

theorem norm_prime_eq_rpow_neg_one₂ : ‖(p : Qb p)‖ = (p : ℝ) ^ (-(1 : ℝ)) := by
  rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_p, Real.rpow_neg_one]

theorem c2_e (ba : Ba K E ϖ) : ‖ϖ ^ (p ^ c * M)‖ = (p : ℝ) ^ (-((p : ℝ) ^ c * M / E)) := by
  rw [norm_pow, ba.2.2.2.2.1, prime_rpow_neg_pow]; congr 2; push_cast; ring

theorem c2_num (ba : Ba K E ϖ) (mo : IsModelPolynomialWithSmallRoots K E b n d β S Ψ R) : 0 < (n / E : ℝ) ∧ (n / E : ℝ) < 1 / 2 ∧ (2 : ℝ) ≤ p ^ b - 1 ∧ ¬ p ∣ p ^ b - 1 ∧ ¬ p ∣ d := by
  obtain ⟨b0, -, -, -, -, -, -, -, l, nd, e, -⟩ := mo
  have E0 : (0 : ℝ) < E := by exact_mod_cast Nat.pos_of_ne_zero ba.2.1
  have p3 : 3 ≤ p ^ b := le_trans (by have := hp.out.two_le; have := ba.1; omega) (Nat.le_self_pow b0 p)
  have q : ¬ p ∣ p ^ b - 1 := fun h => hp.out.one_lt.ne' (Nat.dvd_one.1 (by simpa [Nat.sub_sub_self (show 1 ≤ p ^ b by omega)] using Nat.dvd_sub (dvd_pow_self p b0) h))
  refine ⟨div_pos (by exact_mod_cast Nat.pos_of_ne_zero fun h : n = 0 => nd (h ▸ dvd_zero _)) E0, ?_, ?_, q, fun h => q (e ▸ h.mul_right _)⟩
  · rw [div_lt_div_iff₀ E0 two_pos]; exact_mod_cast (by omega : n * 2 < 1 * E)
  · have : (3 : ℝ) ≤ p ^ b := by exact_mod_cast p3
    linarith

theorem c2_orb (mo : IsModelPolynomialWithSmallRoots K E b n d β S Ψ R) (σ : Qb p ≃ₐ[K] Qb p) {w : Qb p} (hw : w ∈ R) : σ w ∈ R := by
  obtain ⟨-, co, -, -, -, -, hβ, -, -, -, -, -, rfl⟩ := mo
  have k : ∀ P : (Qb p)[X], (∀ i, P.coeff i ∈ K) → P.eval (σ w) = σ (P.eval w) := fun P h => by
    rw [eval_eq_sum_range, eval_eq_sum_range, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, map_pow, show σ (P.coeff i) = P.coeff i from σ.commutes ⟨_, h i⟩]
  refine ⟨?_, (norm_algEquiv_apply_padicAlgCl σ w).trans_lt hw.2⟩
  have := congrArg σ hw.1
  simp only [eval_add, eval_pow, eval_mul, eval_C, map_add, map_mul, map_pow, map_zero, show σ β = β from σ.commutes ⟨_, hβ⟩] at this ⊢
  rwa [k S fun i => (co i).1, k Ψ fun i => (co i).2.1]

end

end ProPGrothendieck.CurveTowers.R
