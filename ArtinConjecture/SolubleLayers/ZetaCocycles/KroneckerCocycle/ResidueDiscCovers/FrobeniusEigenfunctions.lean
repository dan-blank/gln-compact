import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Tower.StandardCovers
noncomputable section
namespace ArtinSoluble.C.Rec.FrobeniusEigenfunction
open Filter Topology Tower₄
open P.Phase (frobeniusZPow frobenius_pow_prime_pow frobeniusIterate_natCast)
variable {p : ℕ} [hp : Fact p.Prime] {g : TiltCp p → ℂ_[p]} {y : TiltCp p} {β : ℂ_[p]}

def cv (x) := co (std p Unit) x ()
theorem norm_cv_lt (x) : ‖cv (p := p) x‖ < 1 := co_lt _ _ _
theorem exists_preimage_of_norm_lt_one (h : ‖y‖ < 1) : ∃ x, cv x = y := (co_surj (std p Unit) fun _ => h).imp fun _ e => congrFun e ()

variable (p) in
def ex (m : ℕ) (l : ℤ) : Unit → PInvertedNaturals p := fun _ => m • ppow p l

theorem ex_surj (a) : ∃ m l, ex p m l = a := let ⟨m, _, e⟩ := exists_eq_nsmul_ppow_neg (a ()); ⟨m, _, funext fun _ => e.symm⟩
theorem deg_ex (m l) : deg (ex p m l) = m * (p : ℝ) ^ l := by simp [deg, ex, ppow, Ser.coe_nat]
theorem deg_inj : Function.Injective (deg (p := p) (ι := Unit)) := fun a b e => funext fun _ => by simpa [deg] using e
theorem mon_ex (m l x) : (std p Unit).mon (ex p m l) x = sharp (frobeniusZPow p l (cv x ^ m)) := by
  simp only [Disc.mon, ex, AddChar.map_nsmul_eq_pow, T_eq]; simp [cv]

def IsHolomorphicOnCover₂ (g : TiltCp p → ℂ_[p]) : Prop := (fun x => g (cv x)) ∈ (std p Unit).hol
def cf (g : TiltCp p → ℂ_[p]) := (std p Unit).coeff fun x => g (cv x)

theorem IsHolomorphicOnCover₂.rel (h : IsHolomorphicOnCover₂ g) {ω : TiltCp p} (hω : ‖ω‖ ≤ 1) {n : ℕ} (hn : n ≠ 0) (e : ∀ y, ‖y‖ < 1 → g (ω * y ^ n) = β * g y) (m l) :
    β * cf g (ex p (n * m) l) = sharp (frobeniusZPow p l (ω ^ m)) * cf g (ex p m l) := by
  have : ∀ a, ∃ m' l', ex p m' l' = a ∧ (ex p m l = a → m' = m ∧ l' = l) := fun a => by
    by_cases h : ex p m l = a
    · exact ⟨m, l, h, by simp⟩
    · simpa only [h, false_imp_iff, and_true] using ex_surj a
  choose M L e1 e2 using this
  have d : ∀ m l, deg (ex p (n * m) l) = n * deg (ex p m l) := by simp [deg_ex, mul_assoc]
  have S : (std p Unit).IsSeries (cf g) _ := Disc.isSeries_coeff h
  have := Ser.hasSum_coeff (D := std p Unit) (f := β • fun x => g (cv x)) (fun a => ex p (n * M a) (L a))
    (fun a => sharp (frobeniusZPow p (L a) (ω ^ M a)) * cf g a) (fun ρ h0 h1 => squeeze_zero (fun _ => by positivity) (fun a => by
      rw [d, e1, norm_mul, norm_sharp]
      refine mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) (norm_frobenius_le_one (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hω) _))
        (Real.rpow_le_rpow_of_exponent_ge h0 h1.le (le_mul_of_one_le_left ?_ (by norm_cast; omega))) (by positivity) (norm_nonneg _)
      rw [← e1 a, deg_ex]; positivity) (S.conv ρ h0 h1)) (fun x => by
      obtain ⟨z, hz⟩ := exists_preimage_of_norm_lt_one (y := ω * cv x ^ n) (by
        rw [norm_mul, norm_pow]; exact mul_lt_one_of_nonneg_of_lt_one_right hω (by positivity) (pow_lt_one₀ (norm_nonneg _) (norm_cv_lt x) hn))
      have := S.sum z
      rw [hz, e _ (norm_cv_lt x)] at this
      refine this.congr_fun fun a => ?_
      have := mon_ex (M a) (L a) z
      rw [e1] at this
      simp [this, mon_ex, hz]; ring) (ex p (n * m) l)
  have k : ∀ a, ex p (n * M a) (L a) = ex p (n * m) l ↔ a = ex p m l := fun a => by
    rw [← deg_inj.eq_iff, d, d, e1, mul_right_inj' (by simpa), deg_inj.eq_iff]
  simpa [k, e2 _ rfl, (Ser.series_smul β S).coeff_eq] using this.tsum_eq.symm

end ArtinSoluble.C.Rec.FrobeniusEigenfunction
