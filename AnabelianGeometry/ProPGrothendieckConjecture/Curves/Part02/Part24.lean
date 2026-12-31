import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part23
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part10
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Main

noncomputable section
namespace ProPGrothendieck.CurveTowers.C
open Filter IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.O ProPGrothendieck.CurveTowers.R AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative Polynomial
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
section
variable {K : IntermediateField ℚ_[p] (Qb p)} {E b m d c i M : ℕ} {ϖ β : Qb p} {S Ψ A S₁ Ψ₁ A₁ : (Qb p)[X]} {R R₁ : Set (Qb p)} {γ : ℝ} {t t₁ : ℕ → Qb p} {Z : Subgroup (Qb p ≃ₐ[K] Qb p)}

theorem co_sc {k : ℕ} (ba : Ba K E ϖ) (mo : IsModelPolynomialWithSmallRoots K E b m d β S Ψ R) (bd : Bd p E b d c i k M (m / E) γ) (ap : HasRootOfUnityLeadingTerms K ϖ c M γ A Ψ t) :
    ‖ϖ ^ (p ^ c * M)‖ ≤ 1 ∧ ‖(p : Qb p)‖ ≤ ‖ϖ ^ (p ^ c * M)‖ ∧ ∀ w ∈ R, ‖ϖ ^ (p ^ c * M) * A.eval w‖ ≤ 1 := by
  obtain ⟨b1, b2, -⟩ := bd.2.2.2.2 _ rfl
  have γ0 : 0 < γ := lt_of_le_of_lt (by positivity) b2
  refine ⟨by rw [c2_e ba]; simpa using (prime_rpow_neg_le_rpow_neg_iff (p := p) (y := 0)).2 (by positivity), by rw [c2_e ba, norm_prime_eq_rpow_neg_one₂, prime_rpow_neg_le_rpow_neg_iff]; linarith, fun w hw => ?_⟩
  rw [mo.2.2.2.2.2.2.2.2.2.2.2.2] at hw
  simpa using r2_O.1 (eval_mem_subring_of_coeff_mem (T := (algebraicIntegerValuationSubring p).toSubring) (P := C (ϖ ^ (p ^ c * M)) * A) (fun i => r2_O.2 (by
    rw [coeff_C_mul]; simpa using r2_add ((ap i).2.2.1.trans (c2_r1.2 γ0).le) (c2_t1 (ap i).2.1))) (r2_O.2 hw.2.le))

theorem co_b (mo : IsModelPolynomialWithSmallRoots K E b m d (β ^ p ^ i) S Ψ R) : ValuationAtLeast₂ (β ^ p ^ i / β ^ p ^ i - 1) γ := by
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  rw [div_self (norm_pos_iff.1 (mo.2.2.2.2.2.2.2.1 ▸ Real.rpow_pos_of_pos p0 _)), sub_self, ValuationAtLeast₂, norm_zero]
  positivity

theorem co_cl (cl : ProPGrothendieck.CurveTowers.R.RamificationAuxiliaryStatement) (ba : Ba K E ϖ) (zp : GaloisSubgroupCondition K Z) (mo : IsModelPolynomialWithSmallRoots K E b m d (β ^ p ^ i) S Ψ R) (hβ : β ∈ K) {n : ℕ} (bd : ∀ k ≤ n, Bd p E b d c i k M (m / E) γ) (ap : HasRootOfUnityLeadingTerms K ϖ c M γ A Ψ t)
    (n0 : ¬ p ∣ n) (t0 : t n ≠ 0) {w w' : Qb p} (hw : w ∈ R) (hw' : w' ∈ R) (e : w' ≠ w) : ∃ σ ∈ Z, (∀ z ∈ R, σ z = z) ∧ ∀ a a' : ℕ, characterValueIs σ (A.eval w) a → characterValueIs σ (A.eval w') a' → ¬ (p : ℤ) ∣ a' - a := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by rintro rfl; simp at n0)
  have h : ∃ j, ¬ p ∣ j + 1 ∧ t (j + 1) ≠ 0 := ⟨n, n0, t0⟩
  have bd := bd _ ((Nat.find_min' h ⟨n0, t0⟩).trans n.le_succ)
  obtain ⟨U, hU⟩ := exists_artinSchreier_root₅ (A.eval w' - A.eval w)
  obtain ⟨σ, s1, s2, s3⟩ := cl p K E ϖ Z b m d _ S Ψ R ba zp mo c i _ M γ A t β hβ bd ap ⟨Nat.find_spec h, fun _ => Nat.find_min' h⟩ (co_b mo) w hw w' hw' e U hU
  obtain ⟨e1, e2, e3⟩ := co_sc ba mo bd ap
  exact ⟨σ, s1, s2, fun a a' x y => not_dvd_of_characterValueIs (by push_cast; exact (co_sub ba.2.2.1 e1 e2 ⟨e3 _ hw', y⟩ ⟨e3 _ hw, x⟩).2) hU s3⟩

theorem co_c2 (c2 : ProPGrothendieck.CurveTowers.R.C2) (ba : Ba K E ϖ) (zp : GaloisSubgroupCondition K Z) (mo : IsModelPolynomialWithSmallRoots K E b m d (β ^ p ^ i) S Ψ R) (mo₁ : IsModelPolynomialWithSmallRoots K E b m d (β ^ p ^ i) S₁ Ψ₁ R₁) (hβ : β ∈ K) (bd : Bd p E b d c i 0 M (m / E) γ)
    (ap : HasRootOfUnityLeadingTerms K ϖ c M γ A Ψ t) (ap₁ : HasRootOfUnityLeadingTerms K ϖ c M γ A₁ Ψ₁ t₁) {w w' z z' : Qb p} (hw : w ∈ R) (hw' : w' ∈ R) (hz : z ∈ R₁) (hz' : z' ∈ R₁) (f : K⟮z⟯ = K⟮w⟯) (e : w' ≠ w) (e' : z' ≠ z)
    (ve : HasValuationEq (t 1 * (w' - w) - t₁ 1 * (z' - z)) (m / E / (p ^ b - 1))) : ∃ σ ∈ Z, (∀ x ∈ R ∪ R₁, σ x = x) ∧ ∀ a₀ a₁ a₂ a₃ : ℕ,
      characterValueIs σ (A.eval w') a₀ → characterValueIs σ (A.eval w) a₁ → characterValueIs σ (A₁.eval z') a₂ → characterValueIs σ (A₁.eval z) a₃ → ¬ (p : ℤ) ∣ a₀ - a₁ - (a₂ - a₃) := by
  obtain ⟨U, hU⟩ := exists_artinSchreier_root₅ (A.eval w' - A.eval w - (A₁.eval z' - A₁.eval z))
  obtain ⟨σ, s1, s2, s3⟩ := c2 p K E ϖ Z b m d _ S Ψ R ba zp mo c i M γ A t S₁ Ψ₁ R₁ A₁ t₁ β hβ mo₁ bd ap ap₁ (co_b mo) w hw w' hw' z hz z' hz' f e e' ve U (by rw [hU]; ring)
  obtain ⟨e1, e2, e3⟩ := co_sc ba mo bd ap
  obtain ⟨-, -, e4⟩ := co_sc ba mo₁ bd ap₁
  exact ⟨σ, s1, s2, fun _ _ _ _ x y x' y' => not_dvd_of_characterValueIs (by
    push_cast; exact (co_sub ba.2.2.1 e1 e2 (co_sub ba.2.2.1 e1 e2 ⟨e3 _ hw', x⟩ ⟨e3 _ hw, y⟩) (co_sub ba.2.2.1 e1 e2 ⟨e4 _ hz', x'⟩ ⟨e4 _ hz, y'⟩)).2) hU s3⟩
end

theorem co_M {K₁ K : IntermediateField ℚ_[p] (Qb p)} {e r k j n : ℕ} {ϖ c : Qb p} (ro : LocalFieldPairCondition K₁ K e r ϖ) (h : c ∈ K₁) (c1 : 1 < ‖c‖) (c2 : ‖c‖ ≤ (p : ℝ) ^ ((p : ℝ) ^ (k + 1) / p ^ j)) (kj : k + 1 ≤ j)
    (kn : p ^ (k + 1) < n) : ∃ a M, ¬ p ∣ M ∧ p ^ a * M ≤ e ∧ HasValuationEq c (-((p ^ a * M : ℕ) / e)) ∧ p ^ a * M * p ^ j < n * e ∧ ‖ϖ ^ (p ^ a * M * p ^ r) * c‖ = 1 := by
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have e0 : 0 < e := Nat.pos_of_ne_zero fun h => ro.2.1.2.1 (by simp [h])
  have e1 : (0 : ℝ) < e := by exact_mod_cast e0
  obtain ⟨m, hm⟩ := (ro.2.2.2 c h).1 fun h => by norm_num [h] at c1
  have m0 : (m / e : ℝ) < 0 := (prime_rpow_neg_lt_rpow_neg_iff (p := p)).1 (by rwa [← hm, neg_zero, Real.rpow_zero])
  rw [div_lt_iff₀ e1, zero_mul] at m0
  obtain ⟨M, rfl⟩ := Int.exists_eq_neg_ofNat (show m ≤ 0 by exact_mod_cast m0.le)
  obtain ⟨a, M, pM, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show M ≠ 0 by rintro rfl; simp at m0) p hp.out.ne_one
  rw [Int.cast_neg, Int.cast_natCast, neg_div] at hm
  rw [hm, ← neg_neg (_ / (p : ℝ) ^ j), prime_rpow_neg_le_rpow_neg_iff, neg_le_neg_iff, div_le_div_iff₀ e1 (by positivity)] at c2
  have c3 : p ^ a * M * p ^ j ≤ p ^ (k + 1) * e := by exact_mod_cast c2
  refine ⟨a, M, pM, Nat.le_of_mul_le_mul_right (c3.trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.out.pos kj))) (pow_pos hp.out.pos j), hm,
    c3.trans_lt (Nat.mul_lt_mul_of_pos_right kn e0), ?_⟩
  rw [norm_mul, norm_pow, ro.2.1.2.2.2.2.1, hm, prime_rpow_neg_pow, ← Real.rpow_add p0]
  convert Real.rpow_zero _
  push_cast
  field_simp
  ring

theorem co_ap {a b c d : ℤ_[p]} (h : (p : ℤ_[p]) ∣ a - b - c + d) : (p : ℤ) ∣ a.appr 1 - b.appr 1 - (c.appr 1 - d.appr 1) := by
  have k : ∀ c : ℤ_[p], ((c.appr 1 : ℕ) : ZMod (p ^ 1)) = PadicInt.toZModPow 1 c := fun _ => rfl
  have : PadicInt.toZModPow 1 (a - b - c + d) = 0 := by rwa [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton, pow_one]
  rw [← pow_one (p : ℤ), ← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← this]
  push_cast
  simp only [k, map_add, map_sub]
  ring

theorem dvd_appr_one_of_dvd {a : ℤ_[p]} (h : (p : ℤ_[p]) ∣ a) : p ∣ a.appr 1 := by
  have : PadicInt.toZModPow 1 a = 0 := by rwa [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton, pow_one]
  simpa using (ZMod.natCast_eq_zero_iff _ _).1 this

variable {Y : ClosedProPSurfaceGroup p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK} {ζ : ℕ → Qb p} {τ : Y.Q →* Multiplicative ℤ_[p]} {W : ValuationSubring T.KK}

end ProPGrothendieck.CurveTowers.C
