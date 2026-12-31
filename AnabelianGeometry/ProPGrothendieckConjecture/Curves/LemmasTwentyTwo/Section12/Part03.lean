import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Part03
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section18.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers.V.L
open IntermediateField Polynomial ProPGrothendieck.AbsoluteGenusZero IsUltrametricDist ProPGrothendieck.CurveTowers.R
open ProPGrothendieck.CurveTowers.T.R hiding NegativePowerCoeff HasInverseSquareLead DerivativeHasNegativePowerLead NonPowerAuxiliaryStatement C2 NonPowerTermRamifies
open AbsoluteGrothendieck.L0 (Qb)
section
open PowerSeries
theorem exists_powerSeries_coeff_ne_zero_and_pow_dvd {k : Type} [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p] {G : k⟦X⟧} (g : G ≠ 0) {o : k} (o0 : o ≠ 0) {M : ℕ} (m0 : M ≠ 0) : ∃ A₀, ∀ A ≠ A₀, ∃ m, ∀ i ≥ m, ∃ f ≤ m, ∃ κ, ¬ p ^ (f + 1) ∣ κ ∧
    ∀ H, H = G ^ A * (PowerSeries.C o + PowerSeries.X) ^ (A + M) → PowerSeries.coeff κ H ≠ 0 ∧ ∀ n, PowerSeries.coeff n H ≠ 0 → p ^ f ∣ n := by
  classical
  obtain ⟨u, hu⟩ : ∃ u, u = PowerSeries.C o + PowerSeries.X := ⟨_, rfl⟩
  have iu : u * u⁻¹ = 1 := PowerSeries.mul_inv_cancel u (by simpa [hu])
  have u0 := left_ne_zero_of_mul_eq_one iu
  have cu : ∀ n, PowerSeries.coeff n (u ^ n) = 1 := fun n => by
    have : u ^ n = ((Polynomial.X + Polynomial.C o) ^ n : Polynomial k) := by simp [hu, add_comm]
    rw [this, Polynomial.coeff_coe, Polynomial.coeff_X_add_C_pow]; simp
  have uq : ∀ A B, A < B → (∃ c, (G * u) ^ A * u ^ M = .C c) → ¬ ∃ c, (G * u) ^ B * u ^ M = .C c := by
    rintro A B l ⟨c, a⟩ ⟨c', b⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt l
    have c0 : c' ≠ 0 := by rintro rfl; exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero g u0)) (pow_ne_zero M u0) (b.trans (map_zero _))
    have := congrArg (PowerSeries.coeff (M * (r + 1))) (show PowerSeries.C (c' ^ A) * u ^ (M * (r + 1)) = .C (c ^ (A + r + 1)) by rw [map_pow, map_pow, ← a, ← b]; ring)
    rw [PowerSeries.coeff_C_mul, cu, PowerSeries.coeff_C, if_neg (by positivity), mul_one] at this
    exact pow_ne_zero _ c0 this
  obtain ⟨A₀, h⟩ : ∃ A₀, ∀ A ≠ A₀, ¬ ∃ c, (G * u) ^ A * u ^ M = .C c := by
    by_cases e : ∃ A c, (G * u) ^ A * u ^ M = .C c
    · exact e.imp fun B b A n a => (lt_or_gt_of_ne n).elim (fun l => uq _ _ l a b) fun l => uq _ _ l b a
    · exact ⟨0, fun A _ a => e ⟨A, a⟩⟩
  refine ⟨A₀, fun A n => ?_⟩
  obtain ⟨m, n0, z⟩ : ∃ m ≠ 0, PowerSeries.coeff m ((G * u) ^ A * u ^ M) ≠ 0 := by
    by_contra! e
    exact h A n ⟨PowerSeries.coeff 0 ((G * u) ^ A * u ^ M), PowerSeries.ext fun j => by rw [PowerSeries.coeff_C]; split_ifs with z; exacts [z ▸ rfl, e j z]⟩
  refine ⟨m, fun i l => ?_⟩
  rw [← hu]
  have lt : ∀ i ≥ m, m < p ^ i := fun i l => l.trans_lt (Nat.lt_pow_self hp.out.one_lt)
  rw [mul_pow, mul_assoc, ← pow_add] at z
  generalize G ^ A * u ^ (A + M) = H at z
  have s : ∃ κ, ¬ p ^ (m + 1) ∣ κ ∧ PowerSeries.coeff κ H ≠ 0 := ⟨m, fun d => (lt _ m.le_succ).not_ge (Nat.le_of_dvd n0.bot_lt d), z⟩
  have t : ∃ f κ, ¬ p ^ (f + 1) ∣ κ ∧ PowerSeries.coeff κ H ≠ 0 := ⟨m, s⟩
  obtain ⟨κ, a, b⟩ := Nat.find_spec t
  refine ⟨_, Nat.find_min' t s, κ, a, ?_⟩
  rintro _ rfl
  refine ⟨b, fun n c => by_contra fun d => ?_⟩
  rcases q : Nat.find t with _ | f
  · simp [q] at d
  · exact Nat.find_min t (q ▸ f.lt_succ_self) ⟨n, q ▸ d, c⟩
end
variable {p : ℕ} [hp : Fact p.Prime]
theorem coeff_derivative_pow_mul_unit_and_pow_dvd {s : ℕ → Qb p} {ω₀ : Qb p} {M j : ℕ} (s1 : ∀ m, ‖s m‖ ≤ 1) (sj : ‖s j‖ = 1) (pj : ¬ p ∣ j) (m0 : M ≠ 0) (o1 : ‖ω₀‖ = 1) : ∃ A₀, ∀ A ≠ A₀, ∃ m, ∀ i ≥ m, ∃ f ≤ m, ∃ κ, ¬ p ^ (f + 1) ∣ κ ∧
    ∀ (y T : ℕ) (ω c : Qb p) (a : (Qb p)[X]) (t : ℕ → Qb p), ‖ω‖ ≤ 1 → ω ^ p ^ y = ω₀ → ‖c‖ = 1 → (∀ m, ‖a.coeff m‖ ≤ 1 ∧ ‖t m‖ ≤ 1 ∧ ‖a.coeff m - t m‖ < 1 ∧ (m ≤ T + 1 → ‖t m ^ p ^ y - c * s m‖ < 1)) →
      ∀ n ≤ T, ∀ x, x = (derivative a ^ A * (C ω + X) ^ (A + M)).coeff n → (n = κ → ¬ ‖x‖ < 1) ∧ (¬ ‖x‖ < 1 → p ^ f ∣ n) := by
  let r := IsLocalRing.residue (algebraicIntegerValuationSubring p)
  have k : ∀ x : algebraicIntegerValuationSubring p, r x = 0 ↔ ‖x.1‖ < 1 := fun x => by
    rw [IsLocalRing.residue_eq_zero_iff]
    exact (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (Qb p) NNReal)) (a := x)).trans (by rw [PadicAlgCl.valuation_def]; rfl)
  have : CharP (IsLocalRing.ResidueField (algebraicIntegerValuationSubring p)) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by rw [← map_natCast r, k]; exact norm_lt_one_of_valuation_ge_pos hasValuationEq_prime_one.le one_pos)
  let G := PowerSeries.mk fun m => r ⟨_, r2_O.2 (s1 (m + 1))⟩ * (m + 1)
  obtain ⟨A₀, h⟩ := exists_powerSeries_coeff_ne_zero_and_pow_dvd p (G := G) (fun e => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := j) (by rintro rfl; simp at pj)
    have := congrArg (PowerSeries.coeff j) e
    rw [PowerSeries.coeff_mk, map_zero, mul_eq_zero, k, ← Nat.cast_succ, CharP.cast_eq_zero_iff _ p] at this
    exact this.elim sj.not_lt pj) (o := r ⟨ω₀, r2_O.2 o1.le⟩) (mt (k _).1 o1.not_lt) m0
  refine ⟨A₀, fun A n => (h A n).imp fun m h i l => (h i l).imp fun f => And.imp_right (Exists.imp fun κ => And.imp_right fun h y T ω c a t w1 wy c1 ha n nT x hx => ?_)⟩
  obtain ⟨h1, h2⟩ := h _ rfl
  generalize A + M = e at *
  let φ := (iterateFrobenius _ p y).comp r
  let a' : PowerSeries (algebraicIntegerValuationSubring p) := PowerSeries.mk fun m => ⟨_, r2_O.2 (ha (m + 1)).1⟩ * (m + 1)
  let χ := a' ^ A * (PowerSeries.C ⟨ω, r2_O.2 w1⟩ + PowerSeries.X) ^ e
  have e1 : x = (PowerSeries.coeff n χ).1 := by
    have : PowerSeries.map (algebraicIntegerValuationSubring p).subtype a' = derivative a := PowerSeries.ext fun m => by simp [a', coeff_derivative]
    rw [hx, ← coeff_coe, ← ValuationSubring.coe_subtype, ← PowerSeries.coeff_map]
    simp [χ, this]
  have e2 : PowerSeries.X ^ (T + 1) ∣ PowerSeries.map φ a' - PowerSeries.C (r ⟨c, r2_O.2 c1.le⟩) * G := PowerSeries.X_pow_dvd_iff.2 fun m o => by
    have u := (k (⟨_, r2_O.2 (ha (m + 1)).1⟩ - ⟨_, r2_O.2 (ha (m + 1)).2.1⟩)).2 (ha (m + 1)).2.2.1
    have v := (k (⟨_, r2_O.2 (ha (m + 1)).2.1⟩ ^ p ^ y - ⟨c, r2_O.2 c1.le⟩ * ⟨_, r2_O.2 (s1 (m + 1))⟩)).2 ((ha (m + 1)).2.2.2 o)
    rw [map_sub, sub_eq_zero] at u v
    rw [map_pow, map_mul, ← u] at v
    ((first | rewrite [map_sub] | erw [map_sub] | simp only [map_sub] | skip); (first | rewrite [PowerSeries.coeff_map] | erw [PowerSeries.coeff_map] | simp only [PowerSeries.coeff_map] | skip); (first | rewrite [PowerSeries.coeff_C_mul] | erw [PowerSeries.coeff_C_mul] | simp only [PowerSeries.coeff_C_mul] | skip); (first | rewrite [PowerSeries.coeff_mk] | erw [PowerSeries.coeff_mk] | simp only [PowerSeries.coeff_mk] | skip); (first | rewrite [PowerSeries.coeff_mk] | erw [PowerSeries.coeff_mk] | simp only [PowerSeries.coeff_mk] | skip); (first | rewrite [map_mul] | erw [map_mul] | simp only [map_mul] | skip); (first | rewrite [map_add] | erw [map_add] | simp only [map_add] | skip); (first | rewrite [map_natCast] | erw [map_natCast] | simp only [map_natCast] | skip); (first | rewrite [map_one] | erw [map_one] | simp only [map_one] | skip); (first | rewrite [← mul_assoc] | erw [← mul_assoc] | simp only [← mul_assoc] | skip); (first | rewrite [← v] | erw [← v] | simp only [← v] | skip); (try with_reducible rfl))
    exact sub_self _
  have e3 := PowerSeries.X_pow_dvd_iff.1 ((e2.trans (sub_dvd_pow_sub_pow _ _ A)).mul_right ((PowerSeries.C (r ⟨ω₀, r2_O.2 o1.le⟩) + PowerSeries.X) ^ e)) n (by omega)
  have e4 : φ ⟨ω, r2_O.2 w1⟩ = r ⟨ω₀, r2_O.2 o1.le⟩ := (map_pow r _ _).symm.trans (congrArg r (Subtype.ext wy))
  rw [sub_mul, show PowerSeries.map φ a' ^ A * _ = PowerSeries.map φ χ by simp only [χ, map_mul, map_pow, map_add, PowerSeries.map_C, PowerSeries.map_X, e4], map_sub, sub_eq_zero, mul_pow, mul_assoc, ← map_pow,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_map] at e3
  have e5 : ‖x‖ < 1 ↔ PowerSeries.coeff n (G ^ A * (PowerSeries.C (r ⟨ω₀, r2_O.2 o1.le⟩) + PowerSeries.X) ^ e) = 0 := by
    rw [e1, ← k, ← map_eq_zero (iterateFrobenius _ p y), show iterateFrobenius _ p y (r _) = _ from e3, mul_eq_zero_iff_left (pow_ne_zero A (mt (k ⟨c, r2_O.2 c1.le⟩).1 c1.not_lt))]
  exact ⟨fun o => mt e5.1 (o ▸ h1), fun o => h2 n (mt e5.2 o)⟩
variable {K : IntermediateField ℚ_[p] (Qb p)} {F : IntermediateField K (Qb p)} {i : ℕ} {δ γ l : ℝ} {d0 : 0 < δ} {w : Qb p}

variable {E b n d A : ℕ} {ϖ β ω : Qb p} {Ψ : (Qb p)[X]} {R : Set (Qb p)}
end ProPGrothendieck.CurveTowers.V.L
