import ZilberPink.Siegel.HeightBound.Classes.TwoKindsOfClasses
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound.OneClassEstimate
open Matrix Complex NumberField
open SiegelZilberPink.MumfordTateComplexityBound (Fld ThetaPointInField House)
variable {g M : ℕ}

def R3 (k : Fld) (x : k) (A p : ℕ) : Prop := x ≠ 0 ∧ p.Prime ∧ ∃ (w : ValuationSubring k) (π : k),
  w.valuation (p : k) < 1 ∧ w.valuation π < 1 ∧ w.valuation x ≤ w.valuation π ^ A

theorem classify (M0 : 0 < M) (k : Fld) [NumberField k] (c₀ : LevelCharacteristic g M) (y : LevelCharacteristic g M → k) (y1 : y c₀ = 1)
    (T₀ : Finset (LevelCharacteristic g M)) (hT₀ : Qtr T₀) (T0 : ∀ c ∈ T₀, y c ≠ 0) (A p : ℕ) (A0 : 0 < A) (pp : p.Prime)
    (pM : ¬ p ∣ M) (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ) (vp : O.valuation (p : ℂ) < 1) (ine : Ine O σ)
    (c₂ : LevelCharacteristic g M) (mv : σ (y c₂) ≠ y c₂) : ∃ c', y c' ≠ 0 ∧ ((∃ T φ c₁, R1 k (fun c => y c / y c') T φ c₁ p) ∨
      (∃ (a : LevelCharacteristic g M → Fin A) (c₁ : LevelCharacteristic g M), R2 k (fun c => y c / y c') (fun c => a c) c₁ p) ∨
      ∃ c, R3 k (y c / y c') A p) := by
  classical
  have : Nonempty (LevelCharacteristic g M) := ⟨c₀⟩
  obtain ⟨c', hc'⟩ := Finite.exists_max fun c => O.valuation (y c : ℂ)
  have y0 : y c' ≠ 0 := fun e => by simpa [e, y1] using hc' c₀
  refine ⟨c', y0, ?_⟩
  have yu : y c₂ = (y c₂ / y c') / (y c₀ / y c') := by rw [y1]; field_simp
  have mem : ∀ c, ((y c / y c' : k) : ℂ) ∈ O := fun c => by
    rw [← O.valuation_le_one_iff]
    simpa using div_le_one_of_le₀ (hc' c) zero_le
  have u0 : ∀ c ∈ T₀, y c / y c' ≠ 0 := fun c hc => div_ne_zero (T0 c hc) y0
  obtain ⟨u, hu⟩ : ∃ u : LevelCharacteristic g M → k, ∀ c, y c / y c' = u c := ⟨_, fun _ => rfl⟩
  simp only [hu] at yu mem u0 ⊢
  by_cases good : ∀ b : SymplecticIntVec g, ∃ c, Cls b c ∧ O.valuation (u c : ℂ) = 1
  · left
    obtain ⟨T, hT, un⟩ := exists_quarter_transversal M0 _ good
    obtain ⟨c₁, mx⟩ := Finite.exists_max fun c => O.valuation ((u c : ℂ) - σ (u c))
    refine ⟨T, (σ : ℂ →+* ℂ).comp (algebraMap k ℂ), c₁, hT, fun e => mv ?_, pp, pM, O, σ, vp, ine, fun _ => rfl, un,
      mem, mx⟩
    have e' : (u c₁ : ℂ) - σ (u c₁) = 0 := sub_eq_zero.2 e
    have fx : ∀ c, σ (u c) = u c := fun c => by
      have := mx c
      rw [e', map_zero, le_zero_iff, map_eq_zero, sub_eq_zero] at this
      exact this.symm
    rw [yu]
    simp [fx]
  right
  push Not at good
  obtain ⟨b, hb⟩ := good
  have wp := (comap_lt (algebraMap k ℂ) O (p : k)).2 (by simpa using vp)
  obtain ⟨π, π0, π1, mx, ord⟩ := unif _ (Nat.cast_ne_zero.2 pp.ne_zero) wp
  choose! a ha using fun c => ord (u c) (mem c)
  by_cases big : ∃ c, u c ≠ 0 ∧ A ≤ a c
  · obtain ⟨c, c0, hc⟩ := big
    exact .inr ⟨c, c0, pp, _, π, wp, π1, (ha c c0).le.trans (pow_le_pow_right_of_le_one' π1.le hc)⟩
  left
  push Not at big
  have pos : ∀ c, Cls b c → u c ≠ 0 → 0 < a c := fun c hc c0 => Nat.pos_of_ne_zero fun e => by
    have h := (comap_lt (algebraMap k ℂ) O (u c)).2
      (lt_of_le_of_ne ((O.valuation_le_one_iff _).2 (mem c)) (hb c hc))
    rw [ha c c0, e, pow_zero] at h
    exact lt_irrefl _ h
  obtain ⟨c₁, h1, h2⟩ := hT₀.2 b
  have ea : ∀ c, u c ≠ 0 → ((if h : u c = 0 then ⟨0, A0⟩ else ⟨a c, big c h⟩ : Fin A) : ℕ) = a c := fun c h => by
    rw [dif_neg h]
  refine ⟨fun c => if h : u c = 0 then ⟨0, A0⟩ else ⟨a c, big c h⟩, c₁, u0 c₁ h1, ?_, ⟨b, fun c hc => ?_⟩, pp, pM, _, π,
    wp, π0, π1, mx, fun c c0 => ?_⟩
  · exact (pos c₁ h2 (u0 c₁ h1)).trans_eq (ea c₁ (u0 c₁ h1)).symm
  · exact or_iff_not_imp_left.2 fun c0 => (pos c hc c0).trans_eq (ea c c0).symm
  · exact (ha c c0).trans (congrArg _ (ea c c0).symm)

def gA (q P : ℕ) : ℕ := 3 * P * (q * q) + 1
def gN (q P : ℕ) : ℕ := q * (2 ^ q * (P * q)) + q * (gA q P ^ q * q)
def gP (q P : ℕ) : ℕ := 3 * P * gN q P + gA q P + P

theorem third {n P Q h : ℝ} (h0 : 0 ≤ h) (P0 : 0 < P) (Q0 : 0 < Q) (e : 3 * P * n ≤ Q) : n * (h / Q) ≤ h / P / 3 := by
  rw [← mul_div_assoc, div_div, div_le_div_iff₀ Q0 (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left e h0]

end SiegelZilberPink.SiegelHeightBound.OneClassEstimate
