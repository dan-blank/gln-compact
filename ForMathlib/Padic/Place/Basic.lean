import ForMathlib.NumberField.Place.AbsoluteValue
import ForMathlib.NumberField.Place.ValuationRing
import ForMathlib.Height.Absolute
import ForMathlib.Padic.Place.Dense
later_mathlib

open IsLocalRing

noncomputable section

namespace PadicComplex

variable {p : ℕ} [Fact p.Prime]

variable (p) in
open Cardinal in
theorem cardinalMk_eq : #ℂ_[p] = 𝔠 := by
  let ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ_[p] := IsAlgClosed.lift
  have injective : Function.Injective fun (z : ℂ_[p]) a ↦ dist z (ι a) := fun z z' eq ↦ by
    simpa using congrFun ((denseRange_of_isAlgClosed ι.toRingHom).equalizer
      (g := dist z) (h := dist z') (by fun_prop) (by fun_prop) eq) z'
  exact ((mk_le_of_injective injective).trans (by simp [mk_real])).antisymm
    (continuum_le_cardinal_of_nontriviallyNormedField ℂ_[p])

end PadicComplex

structure PadicPlace (p : ℕ) [Fact p.Prime] where
  equiv : ℂ ≃+* ℂ_[p]

namespace PadicPlace

variable {p : ℕ} [Fact p.Prime] (v : PadicPlace p)

def abs : AbsoluteValue ℂ ℝ :=
  (NormedField.toAbsoluteValue ℂ_[p]).comp (f := v.equiv.toRingHom) v.equiv.injective

def ofPadic : ℚ_[p] →+* ℂ := v.equiv.symm.toRingHom.comp (algebraMap ℚ_[p] ℂ_[p])

theorem abs_apply (a : ℂ) : v.abs a = ‖v.equiv a‖ := rfl

variable {v} in
theorem equiv_ofPadic (a : ℚ_[p]) : v.equiv (v.ofPadic a) = algebraMap ℚ_[p] ℂ_[p] a :=
  v.equiv.apply_symm_apply _

variable {v} in
theorem abs_ofPadic (a : ℚ_[p]) : v.abs (v.ofPadic a) = ‖a‖ := by
  rw [abs_apply, equiv_ofPadic, norm_algebraMap']

theorem isPadic_abs : v.abs.IsPadic p where
  prime := Fact.out
  isNonarchimedean a b := by
    simpa only [abs_apply, map_add] using IsUltrametricDist.norm_add_le_max (v.equiv a) (v.equiv b)
  apply_prime := by rw [← map_natCast v.ofPadic, abs_ofPadic, Padic.norm_p]

instance : Fact (IsNonarchimedean v.abs) := ⟨v.isPadic_abs.isNonarchimedean⟩

def ring : ValuationSubring ℂ := v.abs.valuationSubring v.isPadic_abs.isNonarchimedean

variable {v} in
theorem ring_valuation_lt_one_iff {a : ℂ} : v.ring.valuation a < 1 ↔ v.abs a < 1 :=
  AbsoluteValue.valuation_lt_one_iff

abbrev Residue : Type := ResidueField v.ring

instance : CharP v.Residue p :=
  v.ring.charP_residueField Fact.out (ring_valuation_lt_one_iff.2 v.isPadic_abs.apply_prime_lt_one)

instance instNonempty : Nonempty (PadicPlace p) :=
  (IsAlgClosed.ringEquiv_of_equiv_of_charZero (by simpa using Cardinal.aleph0_lt_continuum)
    (Cardinal.eq.1 (Cardinal.mk_complex.trans (PadicComplex.cardinalMk_eq p).symm))).map mk

structure IsFrobeniusPow (f : ℕ) (σ : ℂ ≃+* ℂ) : Prop where
  abs_map : ∀ a, v.abs (σ a) = v.abs a
  abs_sub_lt : ∀ a, v.abs a ≤ 1 → v.abs (σ a - a ^ p ^ f) < 1

theorem isFrobeniusPow_refl : v.IsFrobeniusPow 0 (.refl ℂ) where
  abs_map _ := rfl
  abs_sub_lt a _ := by simp

namespace IsFrobeniusPow

variable {v} {f g : ℕ} {ρ σ τ : ℂ ≃+* ℂ}

theorem trans (hσ : v.IsFrobeniusPow f σ) (hτ : v.IsFrobeniusPow g τ) :
    v.IsFrobeniusPow (f + g) (σ.trans τ) where
  abs_map a := (hτ.abs_map _).trans (hσ.abs_map a)
  abs_sub_lt a ha := by
    have congr_σ : v.abs (τ (σ a - a ^ p ^ f)) < 1 := (hτ.abs_map _).trans_lt (hσ.abs_sub_lt a ha)
    have congr_τ : v.abs (τ (a ^ p ^ f) - (a ^ p ^ f) ^ p ^ g) < 1 :=
      hτ.abs_sub_lt _ (by simpa using pow_le_one₀ (v.abs.nonneg a) ha)
    simpa [pow_add, pow_mul] using v.isPadic_abs.isNonarchimedean.abs_add_lt congr_σ congr_τ

theorem pow (hτ : v.IsFrobeniusPow f τ) (m : ℕ) : v.IsFrobeniusPow (f * m) (τ ^ m) := by
  induction m with
  | zero => exact v.isFrobeniusPow_refl
  | succ m ih => exact pow_succ' τ m ▸ ih.trans hτ

theorem trans_symm (hρ : v.IsFrobeniusPow (f + g) ρ) (hτ : v.IsFrobeniusPow g τ) :
    v.IsFrobeniusPow f (ρ.trans τ.symm) where
  abs_map a := by simpa [← hτ.abs_map (τ.symm _)] using hρ.abs_map a
  abs_sub_lt a ha := by
    have congr_τ : v.abs (τ (a ^ p ^ f) - (a ^ p ^ f) ^ p ^ g) < 1 :=
      hτ.abs_sub_lt _ (by simpa using pow_le_one₀ (v.abs.nonneg a) ha)
    rw [← hτ.abs_map]
    simpa [pow_add, pow_mul] using
      v.isPadic_abs.isNonarchimedean.abs_sub_lt (hρ.abs_sub_lt a ha) congr_τ

theorem symm (hσ : v.IsFrobeniusPow 0 σ) : v.IsFrobeniusPow 0 σ.symm :=
  trans_symm (g := 0) v.isFrobeniusPow_refl hσ

end IsFrobeniusPow

abbrev valuation : Valuation ℂ NNReal := v.abs.toValuation v.isPadic_abs.isNonarchimedean

end PadicPlace
