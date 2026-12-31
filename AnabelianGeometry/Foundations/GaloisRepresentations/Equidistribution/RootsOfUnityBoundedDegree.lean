import Mathlib
noncomputable section
open Classical Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace PadicSections.G.FunctionFieldLanglands.CompactMatrixGroups
variable {r : ℕ} [Fact r.Prime] {d : ℕ}
def C4 : Prop := ∀ (E : Type) [Field E] [CharZero E] (N : ℕ) (d : Fin N → ℕ) (I : Ideal (MvPolynomial ((i : Fin N) × Fin (d i) × Fin (d i)) E)),
  (∀ F ∈ I, MvPolynomial.eval (fun x => if x.2.1 = x.2.2 then 1 else 0) F = 0) →
  (∀ F ∈ I, ∀ i (a b : Fin (d i)), a ≠ b → ∑ c, MvPolynomial.X ⟨i, c, a⟩ * MvPolynomial.pderiv ⟨i, c, b⟩ F ∈ I) →
  ∀ F ∈ I, ∀ s : (i : Fin N) → Matrix (Fin (d i)) (Fin (d i)) E, (∀ i, (s i).det = 1) → MvPolynomial.eval (fun x => s x.1 x.2.1 x.2.2) F = 0
def C8 : Prop := ∀ (r : ℕ) [Fact r.Prime] (D : ℕ), ∃ M, 0 < M ∧ ∀ x : PadicAlgCl r, IsOfFinOrder x → (minpoly ℚ_[r] x).natDegree ≤ D → x ^ M = 1
end PadicSections.G.FunctionFieldLanglands.CompactMatrixGroups
