import GaussianModel.QuaternionForms.Length.Matrix.Law.PoleLength

noncomputable section
namespace QuaternionForms.Mx
open GaussianFoundations.Laurent Function Matrix Filter Topology MulOpposite
open Fintype (card)
open scoped ENNReal

open MatrixLaw

variable {A E E' ι κ μ ι' κ' σ : Type} [Ring A] [VField E] [VField E'] [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ'] [Fintype σ]
  {β α : Type*} [MulAction 𝔖 β] {z : β} {a a' : Matrix ι κ E} {b : Matrix κ μ E} {q : Matrix κ ι E} {c e : E} {s s' r r' ε : ℝ} {t : EReal}

section
variable {a a' : Matrix κ κ E}

theorem exists_like_mul (a : Matrix κ κ E) (b : Matrix κ μ E) : ∃ c d, Like a c ∧ Like b d ∧ Like (a * b) (c * d) := by
  classical
  obtain ⟨ρ, h⟩ := exists_mon E κ
  obtain ⟨d, e⟩ := exists_eq_lat (fg_lat b)
  exact ⟨_, ρ d, h a, ⟨fun s => (rks_eq_of_lat e s).trans ((h d).rks s)⟩,
    ⟨fun s => by rw [← _root_.map_mul, ← (h _).rks]; exact rks_eq_of_lat (by rw [lat_mul, lat_mul, e]) s⟩⟩

theorem len_mul_add_pole (a : Matrix κ κ E) (b : Matrix κ μ E) : Mx.len (a * b) + Mx.pole a + Mx.pole b = Mx.pole (a * b) + Mx.len a + Mx.len b := by
  obtain ⟨c, d, h, k, l⟩ := exists_like_mul a b
  simp only [h.len, h.pole, k.len, k.pole, l.len, l.pole, ← mul_add, QuaternionForms.len_mul_add_pole]

theorem HasMean.mul (h : Mx.HasMean a) (k : Mx.HasMean b) : Mx.HasMean (a * b) := by
  obtain ⟨_, _⟩ := h
  obtain ⟨_, _⟩ := k
  have p := ne_top_of_le_ne_top (by finiteness) (pole_mul_le a b)
  exact ⟨ne_top_of_le_ne_top (by finiteness) ((le_self_add.trans le_self_add).trans (len_mul_add_pole a b).le), p⟩

section
variable [DecidableEq κ]

@[simp] theorem len_one : Mx.len (1 : Matrix κ κ E) = 0 := by simp [len_eq_zero_iff, rks_one]

theorem Within.rks_mul_left (h : Mx.Within r r a) (s : ℝ) (b : Matrix κ μ E) : Mx.rks s (a * b) = Mx.rks (s - r) b :=
  (rks_mul_le_of_left h.le ..).antisymm (by simpa [← Matrix.mul_assoc, Ring.inverse_mul_cancel _ h.unit] using rks_mul_le_of_left h.inv (s - r) (a * b))

end

end

end QuaternionForms.Mx
