import GaussianModel.QuaternionForms.Length.Theorems
import GaussianModel.QuaternionForms.ValuedField.GenericMaps.Results
import GaussianModel.QuaternionForms.Rings.IndependentCopies

noncomputable section
namespace QuaternionForms.Sheaf
open GaussianFoundations.Laurent Set Function Filter
variable {E : Type} [CField E] {Z : Type*} {R : Subring (Z → E)} {l : Filter Z} {a b : Z → E}

def form {κ : Type} [Fintype κ] (c : κ → R) (z : Z) (u : κ → E) : E := ∑ j, (c j).1 z * u j

section
variable {κ κ' : Type} [Fintype κ] [Fintype κ'] {c : κ → R} {c' : κ' → R} {z : Z} {u : κ → E} {u' : κ' → E}

@[simp] theorem form_elim : form (Sum.elim c c') z (Sum.elim u u') = form c z u + form c' z u' := by simp [form]
@[simp] theorem form_zero : form (0 : κ → R) z u = 0 := by simp [form]
@[simp] theorem form_neg : form (-c) z u = -form c z u := by simp [form]

end

theorem generic_complement {a e : E} {γ : Const E} (g : IsGeneric (Const.incl E).toNHom {a, e} γ) (r : ‖e‖ = 1 - ‖a‖) :
    IsUnit (a + γ * e * γ) ∧ a * Ring.inverse (a + γ * e * γ) * a = a := by
  obtain ⟨b, q⟩ := OpField.regular a
  have r₁ : ‖1 - a * b‖ = ‖e‖ := by rw [rank_one_sub (by rw [← mul_assoc, q]), rank_mul_quasi q, r]
  have r₂ : ‖1 - b * a‖ = ‖e‖ := by rw [rank_one_sub (by rw [mul_assoc, ← mul_assoc a, q]), rank_quasi_mul q, r]
  have z₁ : (1 - a * b) * a = 0 := by simp [sub_mul, q]
  have z₂ : a * (1 - b * a) = 0 := by simp [mul_sub, ← mul_assoc, q]
  have S p (m : p ∈ swapsOf (Const.incl E).toNHom {a, e}) :
      ∃ θ : Eˣ, (Const.incl E).toNHom p.2 = θ ∧ p.1 • a = θ * a * θ⁻¹ ∧ p.1 • e = θ * e * θ⁻¹ := by
    obtain ⟨θ, t⟩ := m.1.map (Const.incl E).toNHom
    exact ⟨θ, t.symm, by simp only [Units.eq_mul_inv_iff_mul_eq, t, m.2 a (by simp), m.2 e (by simp), and_self]⟩
  have A : ‖(1 - a * b) * γ * e‖ = _ := g.rank_mul_of_swaps (Const.incl E).toNHom fun p m => by
    obtain ⟨θ, t, x, y⟩ := S p m
    have := congrArg (p.1 • ·) z₁
    simp only [smul_mul', x, ← mul_assoc, smul_zero, Units.mul_left_eq_zero] at this
    exact t ▸ ⟨⟨p.1 • (1 - a * b) * θ, by rw [mul_one_sub, ← mul_assoc, this]; simp⟩, _, y⟩
  have B : ‖e * γ * (1 - b * a)‖ = _ := g.rank_mul_of_swaps (Const.incl E).toNHom fun p m => by
    obtain ⟨θ, t, x, y⟩ := S p m
    have := congrArg (p.1 • ·) z₂
    simp only [smul_mul', x, mul_assoc, smul_zero, Units.mul_right_eq_zero] at this
    exact t ▸ ⟨⟨θ, by simp [y]⟩, θ⁻¹ * p.1 • (1 - b * a), by rw [mul_assoc, one_sub_mul, mul_assoc, this]; simp⟩
  simp only [r₁, r₂, min_self] at A B
  have key {y w} (h : (a + γ * e * γ) * y = a * w) : e * (γ * y) = 0 ∧ a * y = a * w := by
    have k := congrArg ((1 - a * b) * ·) h
    have := rank_frobenius ((1 - a * b) * γ) e (γ * y)
    simp only [← mul_assoc, mul_add, z₁, zero_add, zero_mul] at k
    have : e * (γ * y) = 0 := by simpa [← mul_assoc, k, A] using this
    exact ⟨this, by simpa [add_mul, mul_assoc, this] using h⟩
  have u : IsUnit (a + γ * e * γ) := by
    obtain ⟨c, h⟩ := OpField.regular (a + γ * e * γ)
    obtain ⟨k, k'⟩ := key (y := 1 - c * (a + γ * e * γ)) (w := 0) (by simp [mul_one_sub, ← mul_assoc, h])
    suffices 1 - c * (a + γ * e * γ) = 0 by rw [isUnit_iff_rank, ← rank_quasi_mul h, ← sub_eq_zero.1 this, norm_one]
    generalize 1 - c * (a + γ * e * γ) = y at k k'
    have := rank_frobenius (e * γ) (1 - b * a) y
    rw [B, r₂] at this; simpa [mul_assoc, one_sub_mul, k, k'] using this
  exact ⟨u, by simpa [mul_assoc] using (key (w := 1) (Ring.mul_inverse_cancel_left _ _ u)).2⟩

end QuaternionForms.Sheaf
