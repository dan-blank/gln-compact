import ZilberPink.Siegel.HeightBound.Classes.ClassLemmas
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound.OneClassEstimate
open Matrix Complex NumberField
open SiegelZilberPink.MumfordTateComplexityBound (Fld ThetaPointInField House)
variable {g M : ℕ}

def R1 (k : Fld) (u : LevelCharacteristic g M → k) (T : Finset (LevelCharacteristic g M)) (φ : k →+* ℂ) (c₁ : LevelCharacteristic g M) (p : ℕ) : Prop :=
  Qtr T ∧ (u c₁ : ℂ) ≠ φ (u c₁) ∧ p.Prime ∧ ¬ p ∣ M ∧ ∃ (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ),
    O.valuation (p : ℂ) < 1 ∧ Ine O σ ∧ (∀ a : k, σ a = φ a) ∧ (∀ c ∈ T, O.valuation (u c : ℂ) = 1) ∧
    (∀ c, (u c : ℂ) ∈ O) ∧ ∀ c, O.valuation ((u c : ℂ) - φ (u c)) ≤ O.valuation ((u c₁ : ℂ) - φ (u c₁))
def R2 (k : Fld) (u : LevelCharacteristic g M → k) (a : LevelCharacteristic g M → ℕ) (c₁ : LevelCharacteristic g M) (p : ℕ) : Prop :=
  u c₁ ≠ 0 ∧ 0 < a c₁ ∧ (∃ b : SymplecticIntVec g, ∀ c, Cls b c → u c = 0 ∨ 0 < a c) ∧ p.Prime ∧ ¬ p ∣ M ∧
    ∃ (w : ValuationSubring k) (π : k), w.valuation (p : k) < 1 ∧ π ≠ 0 ∧ w.valuation π < 1 ∧
      (∀ y, w.valuation y < 1 → w.valuation y ≤ w.valuation π) ∧
      ∀ c, u c ≠ 0 → w.valuation (u c) = w.valuation π ^ a c

theorem big_field (k : Fld) [NumberField k] (φ : k →+* ℂ) : ∃ (k' : Fld) (_ : NumberField k') (ι ι' : k →+* k'),
    Module.finrank ℚ k' ≤ Module.finrank ℚ k ^ 2 ∧ (∀ a, (ι a : ℂ) = a) ∧ ∀ a, (ι' a : ℂ) = φ a := by
  let e : k ≃ₐ[ℚ] φ.toRatAlgHom.fieldRange := φ.toRatAlgHom.equivFieldRange
  have : FiniteDimensional ℚ φ.toRatAlgHom.fieldRange := e.toLinearEquiv.finiteDimensional
  refine ⟨k ⊔ φ.toRatAlgHom.fieldRange, NumberField.of_module_finite ℚ _,
    (IntermediateField.inclusion le_sup_left).toRingHom,
    φ.codRestrict _ fun a => (le_sup_right : _ ≤ k ⊔ φ.toRatAlgHom.fieldRange) ⟨a, rfl⟩, ?_, fun _ => rfl, fun _ => rfl⟩
  rw [sq]
  exact (IntermediateField.finrank_sup_le _ _).trans (by rw [← e.toLinearEquiv.finrank_eq])

theorem not_two (lv : IsGoodLevelWithMarking g M) {p : ℕ} (h : ¬ p ∣ M) : p ≠ 2 := by
  rintro rfl
  exact h (Dvd.dvd.trans (by norm_num) lv.1)

theorem valuation_level_mul_prime_eq_one {O : ValuationSubring ℂ} {p l : ℕ} (pp : p.Prime) (lp : l.Prime) (h : ¬ p ∣ M) (hl : l ≠ p)
    (vp : O.valuation (p : ℂ) < 1) : O.valuation (M * l : ℂ) = 1 := by
  have := val_cop O vp pp (n := M * l) fun h' => ((Nat.Prime.dvd_mul pp).1 h').elim h
    fun h'' => hl ((Nat.prime_dvd_prime_iff_eq pp lp).1 h'').symm
  rwa [Nat.cast_mul] at this

theorem ht_root {k : Type} [Field k] [NumberField k] {x : k} {n : ℕ} (n0 : n ≠ 0) (h : x ^ n = 1) :
    Height.logHeight₁ x = 0 := by
  have := Height.logHeight₁_pow x n
  rw [h, Height.logHeight₁_one] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (Nat.cast_ne_zero.2 n0)

theorem ht_div {k : Type} [Field k] [NumberField k] (x y : k) :
    Height.logHeight₁ (x / y) ≤ Height.logHeight₁ x + Height.logHeight₁ y := by
  rw [div_eq_mul_inv, ← Height.logHeight₁_inv y]
  exact Height.logHeight₁_mul_le _ _

end SiegelZilberPink.SiegelHeightBound.OneClassEstimate
