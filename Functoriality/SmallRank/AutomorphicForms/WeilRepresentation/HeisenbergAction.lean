import Mathlib
section
open Matrix MeasureTheory
open scoped ENNReal
noncomputable section
namespace CellEstimates
variable {A : Type} [CommRing A] [Invertible (2 : A)] {n : ℕ}

def heis (ψ : AddChar A Circle) (v : Fin n ⊕ Fin n → A) (Φ : (Fin n → A) → ℂ) :
    (Fin n → A) → ℂ := fun x =>
  (ψ (x ⬝ᵥ (fun i => v (.inr i)) + ⅟2 * ((fun i => v (.inl i)) ⬝ᵥ fun i => v (.inr i))) : ℂ) *
    Φ (x + fun i => v (.inl i))
end CellEstimates
end
end
section
open Matrix MeasureTheory
noncomputable section
namespace CellEstimates
variable {A : Type} [CommRing A] [Invertible (2 : A)] {n : ℕ}

def omN (ψ : AddChar A Circle) (b : Matrix (Fin n) (Fin n) A) (Φ : (Fin n → A) → ℂ) :
    (Fin n → A) → ℂ := fun x => (ψ (⅟2 * (x ⬝ᵥ b *ᵥ x)) : ℂ) * Φ x
def omM (c : ℂ) (a : Matrix (Fin n) (Fin n) A) (Φ : (Fin n → A) → ℂ) : (Fin n → A) → ℂ :=
  fun x => c * Φ (x ᵥ* a)
def omW [MeasurableSpace (Fin n → A)] (μ : Measure (Fin n → A)) (ψ : AddChar A Circle) (γ₀ : ℂ)
    (Φ : (Fin n → A) → ℂ) : (Fin n → A) → ℂ := fun y => γ₀ * ∫ x, Φ x * ψ (x ⬝ᵥ y) ∂μ

theorem heis_elim (ψ : AddChar A Circle) (x₀ y₀ : Fin n → A) (Φ : (Fin n → A) → ℂ) (x : Fin n → A) :
    heis ψ (Sum.elim x₀ y₀) Φ x = (ψ (x ⬝ᵥ y₀ + ⅟2 * (x₀ ⬝ᵥ y₀)) : ℂ) * Φ (x + x₀) := rfl

omit [Invertible (2 : A)] in
theorem psi_mul (ψ : AddChar A Circle) {a b c d : A} (h : a + b = c + d) :
    (ψ a : ℂ) * ψ b = ψ c * ψ d := by
  rw [← Circle.coe_mul, ← Circle.coe_mul, ← ψ.map_add_eq_mul, ← ψ.map_add_eq_mul, h]

theorem weilUnipotent_heisenberg (ψ : AddChar A Circle) (b : Matrix (Fin n) (Fin n) A) (hb : b.IsSymm)
    (Φ : (Fin n → A) → ℂ) (v : Fin n ⊕ Fin n → A) :
    omN ψ b (heis ψ v Φ) = heis ψ (v ᵥ* fromBlocks 1 (-b) 0 1) (omN ψ b Φ) := by
  obtain ⟨x₀, y₀, rfl⟩ : ∃ x₀ y₀, v = Sum.elim x₀ y₀ := ⟨_, _, (Sum.elim_comp_inl_inr v).symm⟩
  funext x
  rw [vecMul_fromBlocks, omN, heis_elim, heis_elim, omN]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, vecMul_one, vecMul_zero, add_zero]
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  apply psi_mul
  have e : x₀ ᵥ* b = b *ᵥ x₀ := by rw [← mulVec_transpose, hb.eq]
  have e2 : x₀ ⬝ᵥ b *ᵥ x = x ⬝ᵥ b *ᵥ x₀ := by rw [dotProduct_mulVec, e, dotProduct_comm]
  simp only [vecMul_neg, e, mulVec_add, dotProduct_add, add_dotProduct, dotProduct_neg, e2]
  linear_combination (-(x ⬝ᵥ b *ᵥ x₀)) * invOf_mul_self (2 : A)

theorem weilLevi_heisenberg (ψ : AddChar A Circle) (c : ℂ) (a a' : Matrix (Fin n) (Fin n) A) (ha : a' * a = 1)
    (Φ : (Fin n → A) → ℂ) (v : Fin n ⊕ Fin n → A) :
    omM c a (heis ψ v Φ) = heis ψ (v ᵥ* fromBlocks a' 0 0 aᵀ) (omM c a Φ) := by
  obtain ⟨x₀, y₀, rfl⟩ : ∃ x₀ y₀, v = Sum.elim x₀ y₀ := ⟨_, _, (Sum.elim_comp_inl_inr v).symm⟩
  funext x
  rw [vecMul_fromBlocks, omM, heis_elim, heis_elim, omM]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, vecMul_zero, add_zero, zero_add,
    vecMul_transpose, dotProduct_mulVec, add_vecMul, vecMul_vecMul, ha, vecMul_one]
  ring

theorem weilWeylElement_heisenberg [MeasurableSpace (Fin n → A)] [MeasurableAdd (Fin n → A)]
    (μ : Measure (Fin n → A)) [μ.IsAddRightInvariant] (ψ : AddChar A Circle) (γ₀ : ℂ)
    (Φ : (Fin n → A) → ℂ) (v : Fin n ⊕ Fin n → A) :
    omW μ ψ γ₀ (heis ψ v Φ) = heis ψ (v ᵥ* fromBlocks 0 (-1) 1 0) (omW μ ψ γ₀ Φ) := by
  obtain ⟨x₀, y₀, rfl⟩ : ∃ x₀ y₀, v = Sum.elim x₀ y₀ := ⟨_, _, (Sum.elim_comp_inl_inr v).symm⟩
  funext y
  rw [vecMul_fromBlocks, omW, heis_elim, omW, mul_left_comm]
  congr 1
  rw [← integral_const_mul]
  refine Eq.trans ?_ (integral_add_right_eq_self (μ := μ) _ x₀)
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [heis_elim, Sum.elim_comp_inl, Sum.elim_comp_inr, vecMul_one, vecMul_zero, add_zero,
    zero_add, vecMul_neg]
  rw [mul_right_comm, mul_left_comm, mul_comm (Φ _)]
  congr 1
  apply psi_mul
  simp only [dotProduct_add, add_dotProduct, dotProduct_neg, dotProduct_comm y x₀,
    dotProduct_comm y₀ x₀]
  linear_combination (x₀ ⬝ᵥ y₀) * invOf_mul_self (2 : A)
end CellEstimates
end
end
