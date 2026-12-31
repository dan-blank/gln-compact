import Mathlib

noncomputable section
namespace QuaternionForms.Modular.Forms
open Complex ModularForm
open scoped Real NumberTheorySymbols

variable {a b c d : ℤ} {z : ℂ}

def zeta (n : ℤ) : ℂ := exp (n * (π * I / 12))

theorem zeta_add (m n : ℤ) : zeta (m + n) = zeta m * zeta n := by simp [zeta, add_mul, exp_add]

theorem zeta_congr {m n : ℤ} (h8 : (m : ZMod 8) = n) (h3 : (m : ZMod 3) = n) : zeta m = zeta n := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h8 h3
  obtain ⟨k, rfl⟩ : ∃ k, m = n + 24 * k := ⟨(m - n) / 24, by omega⟩
  exact exp_eq_exp_iff_exists_int.2 ⟨k, by push_cast; ring⟩

def root (z : ℂ) : ℂ := exp (log z / 2) * zeta (-3)

theorem eta_add (z : ℂ) (k : ℤ) : η (z + k) = zeta k * η z := by
  have h1 : Function.Periodic.qParam 1 (z + k) = Function.Periodic.qParam 1 z := exp_eq_exp_iff_exists_int.2 ⟨k, by push_cast; ring⟩
  have h2 : Function.Periodic.qParam 24 (z + k) = zeta k * Function.Periodic.qParam 24 z := by
    simp only [Function.Periodic.qParam, zeta, ← exp_add]; congr 1; push_cast; ring
  simp only [ModularForm.eta, eta_q, h1, h2, mul_assoc]

def EtaLaw (a b : ℤ) (c : ℕ) (d : ℤ) : Prop := ∀ z : ℂ, 0 < z.im →
  η ((a * z + b) / (c * z + d)) = J(d | c) * zeta ((a + d) * c - b * d * (c ^ 2 - 1) - 3 * c + 3) * root (c * z + d) * η z

theorem EtaLaw.shift {c : ℕ} (h : EtaLaw a b c d) (hc : Odd c) (hd : a * d - b * c = 1) (k : ℤ) : EtaLaw a (b + a * k) c (d + c * k) := fun z hz => by
  have e := h (z + k) (by simpa)
  rw [show c * (z + k) + d = c * z + (d + c * k : ℤ) by push_cast; ring, show a * (z + k) + b = a * z + (b + a * k : ℤ) by push_cast; ring] at e
  have : (a + (d + c * k)) * c - (b + a * k) * (d + c * k) * (c ^ 2 - 1) - 3 * c + 3 =
      (a + d) * c - b * d * (c ^ 2 - 1) - 3 * c + 3 + k - c * (c ^ 2 - 1) * (k * (2 * b + k * a)) := by linear_combination -k * ((c : ℤ) ^ 2 - 1) * hd
  have h3 : ∀ c : ZMod 3, c * (c ^ 2 - 1) = 0 := by decide
  have h8 : (c : ZMod 8) ^ 2 = 1 := by obtain ⟨u, rfl⟩ := hc; push_cast; generalize (u : ZMod 8) = u; revert u; decide
  have drop (m n : ℤ) : zeta (m - c * (c ^ 2 - 1) * n) = zeta m := zeta_congr (by simp [h8]) (by push_cast; rw [h3]; simp)
  rw [e, eta_add, jacobiSym.mod_left' (Int.add_mul_emod_self_left d c k), this, drop, zeta_add _ k]
  ring

end QuaternionForms.Modular.Forms
