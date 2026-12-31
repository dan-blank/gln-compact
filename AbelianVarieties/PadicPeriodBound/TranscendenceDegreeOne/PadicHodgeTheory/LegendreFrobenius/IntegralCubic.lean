import AbelianVarieties.MumfordTate.TateForms.EllipticCurves.Frobenius.KedlayaMatrix
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.KedlayaFrobenius.BinomialSeries
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.LegendreFamily.IsogeniesTransportFrobenius

open Polynomial Filter
noncomputable section
namespace MumfordTateTateForms.LG.Sd.K
variable {p : ℕ} [hp : Fact p.Prime]
def O (p : ℕ) [Fact p.Prime] : Subring ℂ_[p] where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' a b := (norm_mul_le _ _).trans (mul_le_one₀ a (norm_nonneg _) b)
  one_mem' := norm_one.le
  add_mem' a b := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
  zero_mem' := by simp
  neg_mem' a := by simpa using a
theorem O.le (x : O p) : ‖(x : ℂ_[p])‖ ≤ 1 := x.2
theorem nq (x : ℚ_[p]) : ‖algebraMap ℚ_[p] ℂ_[p] x‖ = ‖x‖ := norm_algebraMap' _ x
def ι : ℤ_[p] →+* O p := ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom).codRestrict _ fun x => (nq (x : ℚ_[p])).trans_le x.2
theorem norm_p : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), nq, Padic.norm_p]
theorem two_unit (h : p ≠ 2) : IsUnit (2 : ℤ_[p]) := by
  rw [PadicInt.isUnit_iff, PadicInt.norm_def]
  have := KE.kedlaya_padic_norm_two_eq_one h; push_cast; exact this
def Reduces (Q : ℂ_[p][X]) (n : ℕ) (R : ℂ_[p][X]) (t : Fin 2 → ℂ_[p]) : Prop := ∃ S : ℂ_[p][X],
  R = (C (t 0) + C (t 1) * X) * Q ^ n + derivative S * Q - C ((n : ℂ_[p]) - 1 / 2) * S * derivative Q
abbrev FunctionalSequence (p : ℕ) [Fact p.Prime] := ℕ → (O p)[X] → ℂ_[p]

structure IsFn (G : (O p)[X]) (ρ : FunctionalSequence p) : Prop where
  add : ∀ n R S, ρ n (R + S) = ρ n R + ρ n S
  smul : ∀ n (c : O p) R, ρ n (C c * R) = c * ρ n R
  up : ∀ n R, ρ (n + 1) (G * R) = ρ n R
  ex : ∀ n S, 2 * ρ n (derivative S) = (2 * n + 1) * ρ (n + 1) (S * derivative G)
structure Cub (Q : (O p)[X]) : Prop where
  two : p ≠ 2
  mon : Q.Monic
  deg : Q.natDegree = 3
  cop : IsCoprime Q (derivative Q)

variable {G Q E : (O p)[X]} {ρ : FunctionalSequence p}
namespace IsFn
variable (h : IsFn G ρ)
include h
theorem nat (n c : ℕ) (R) : ρ n (c * R) = c * ρ n R := by simpa using h.smul n c R
theorem neg (n R) : ρ n (-R) = -ρ n R := by simpa using h.smul n (-1) R
theorem sub (n R S) : ρ n (R - S) = ρ n R - ρ n S := by rw [sub_eq_add_neg, h.add, h.neg, sub_eq_add_neg]
theorem functional_add_pow_mul (n k R) : ρ (n + k) (G ^ k * R) = ρ n R := by
  induction k with
  | zero => simp
  | succ k ih => rw [← add_assoc, pow_succ', mul_assoc, h.up, ih]
theorem ex' (n S) : 2 * ρ n (derivative S * G) = (2 * n - 1) * ρ n (S * derivative G) := by
  have := h.ex n (S * G)
  rw [derivative_mul, h.add, show S * G * derivative G = G * (S * derivative G) by ring, h.up] at this
  linear_combination this
theorem int {n : ℕ} {c t₀ t₁ : O p} {R S : (O p)[X]} (e : C c * R = (C t₀ + C t₁ * X) * G ^ n +
    2 * derivative S * G - (2 * (n : (O p)[X]) - 1) * S * derivative G) : c * ρ n R = t₀ * ρ 0 1 + t₁ * ρ 0 X := by
  have e' : C c * R = G ^ n * (C t₀ * 1 + C t₁ * X) + ((2 : ℕ) : (O p)[X]) * (derivative S * G) - ((2 * n : ℕ) : (O p)[X]) * (S * derivative G) +
      S * derivative G := by rw [e]; push_cast; ring
  have u := h.functional_add_pow_mul 0 n (C t₀ * 1 + C t₁ * X)
  rw [zero_add] at u
  rw [← h.smul, e', h.add, h.sub, h.add, u, h.add, h.smul, h.smul, h.nat, h.nat]
  push_cast; linear_combination h.ex' n S
end IsFn

theorem Cub.int (h : Cub Q) (n m e e' : ℕ) (he : 2 * n ≤ p ^ (e + 1)) (he' : 2 * m + 1 < p ^ (e' + 1))
    (R : (O p)[X]) (hR : R.natDegree ≤ 3 * n + (m + 1)) : ∃ (S : (O p)[X]) (t₀ t₁ : O p),
    C ((p : O p) ^ e' * (p : O p) ^ e) * R = (C t₀ + C t₁ * X) * Q ^ n +
      2 * derivative S * Q - (2 * (n : (O p)[X]) - 1) * S * derivative Q := by
  obtain ⟨S₁, R₁, -, hR₁, h1⟩ := KE.red_zero h.mon h.deg h.cop n m ((p : O p) ^ e)
    (fun j hj => by
      simpa [map_ofNat] using map_dvd (ι (p := p)) (KE.kedlaya_natCast_dvd_padicInt_pow (p := p) e (2 * j + 1) (by omega) (by omega))) R hR
  have h2u : IsUnit (2 : O p) := by simpa only [map_ofNat] using (two_unit h.two).map (ι (p := p))
  obtain ⟨S₂, t₀, t₁, -, h2⟩ := KE.red_inf h2u h.mon h.deg m ((p : O p) ^ e')
    (fun j hj => by
      simpa [map_ofNat] using map_dvd (ι (p := p)) (KE.kedlaya_natCast_dvd_padicInt_pow (p := p) e' (2 * j + 1) (by omega) (by omega))) R₁ hR₁
  exact ⟨_, t₀, t₁, KE.kedlaya_reduction_combination _ _ _ _ _ _ _ _ _ n h1 h2⟩

theorem p_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos

theorem IsFn.le (h : IsFn Q ρ) (c : Cub Q) (n m e e' : ℕ) (he : 2 * n ≤ p ^ (e + 1)) (he' : 2 * m + 1 < p ^ (e' + 1))
    (R : (O p)[X]) (hR : R.natDegree ≤ 3 * n + (m + 1)) : ‖ρ n R‖ ≤ max ‖ρ 0 1‖ ‖ρ 0 X‖ * (p ^ e' * p ^ e) := by
  obtain ⟨S, t₀, t₁, k⟩ := c.int n m e e' he he' R hR
  have := congrArg norm (h.int k)
  push_cast at this
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_p, inv_pow, inv_pow, ← mul_inv] at this
  have q := p_pos (p := p)
  rw [mul_comm, ← inv_mul_le_iff₀ (by positivity), this]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ ?_) <;> rw [norm_mul] <;>
    exact mul_le_of_le_one_left (norm_nonneg _) (O.le _)

abbrev up (R : (O p)[X]) : ℂ_[p][X] := R.map (O p).subtype
theorem red_smul {Q R : ℂ_[p][X]} {n t} (c : ℂ_[p]) (h : Reduces Q n R t) : Reduces Q n (C c * R) (c • t) := by
  obtain ⟨S, h⟩ := h
  exact ⟨C c * S, by simp only [Pi.smul_apply, smul_eq_mul, C_mul, derivative_C_mul]; linear_combination C c * h⟩
theorem Cub.ex (c : Cub Q) (n R) : ∃ t, Reduces (up Q) n (up R) t := by
  have l := fun k => Nat.lt_pow_self (n := k) hp.out.one_lt
  obtain ⟨S, t₀, t₁, k⟩ := c.int n R.natDegree (2 * n) (2 * R.natDegree) (by have := l (2 * n + 1); omega) (l _) R (by omega)
  generalize hc : (p : O p) ^ (2 * R.natDegree) * (p : O p) ^ (2 * n) = a at k
  have a0 : (a : ℂ_[p]) ≠ 0 := by rw [← hc]; simp [hp.out.ne_zero]
  have : Reduces (up Q) n (C (a : ℂ_[p]) * up R) ![t₀, t₁] := ⟨2 * up S, by
    have := congrArg up k
    simp only [up, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, map_C, map_X,
      ← derivative_map, Polynomial.map_ofNat, Polynomial.map_natCast, Polynomial.map_one] at this
    have e := KE.kedlaya_C_sub_half_mul_two (F := ℂ_[p]) two_ne_zero n
    simp only [derivative_mul, derivative_ofNat]
    exact this.trans (by rw [← e]; simp only [up]; change _ = (C ((O p).subtype t₀) + C ((O p).subtype t₁) * X) * _ + _ - _; ring)⟩
  have := red_smul (a : ℂ_[p])⁻¹ this
  rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ a0, C_1, one_mul] at this
  exact ⟨_, this⟩
end MumfordTateTateForms.LG.Sd.K
