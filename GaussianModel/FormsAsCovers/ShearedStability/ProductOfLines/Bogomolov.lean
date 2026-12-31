import GaussianModel.FormsAsCovers.ShearedStability.ShearedCentralCharge

noncomputable section

namespace FormsAsCovers.Shear
open CategoryTheory Limits Real Set Filter Topology RamanujanBound RamanujanBound.Slicing
open scoped ComplexConjugate

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {M : Type*} [Category M] [Preadditive M] [HasZeroObject M] [HasShift M ℤ] [∀ n : ℤ, (shiftFunctor M n).Additive] [Pretriangulated M]

structure Constants where
  (rows : Finset ℤ) (coeff : ℤ → ℂ) (upper : ℝ) (lower : ℤ → ℝ)

def Constants.prod {D M : Type*} (k : Constants) (row : ℤ → M → D) (ζ : D → ℂ) (E : M) : ℂ := ∑ n ∈ k.rows, k.coeff n * ζ (row n E)

structure Iterates (k : Constants) (C : ℝ) (row : ℤ → M → D) (rel : Stability D → Stability M → Prop) : Prop where
  le : 4 ≤ C
  exact (n) {A B E} : IsExt A B E → IsExt (row n A) (row n B) (row n E)
  complete {σ τ} : rel σ τ → IsComplete σ
  Z {σ τ} : rel σ τ → ∀ E, τ.Z E = k.prod row σ.Z E
  le_mass {σ τ} : rel σ τ → ∀ n E, σ.mass (row n E) ≤ k.lower n * τ.mass E
  lift {σ τ σ' d} : rel σ τ → 0 ≤ d → C * d ≤ 1 → σ.Turns σ'.toSlicing id (2 * d) → Comparable σ σ' 2 →
    (∀ A, ‖σ'.Z A - σ.Z A‖ ≤ d * σ.mass A) → ∃ τ', rel σ' τ' ∧ τ.Turns τ'.toSlicing id (C * d)

def IsIterated (k : Constants) (C : ℝ) (row : ℤ → M → D) (σ : Stability D) (τ : Stability M) : Prop := ∃ rel, Iterates k C row rel ∧ rel σ τ

variable [IsTriangulated D] [IsTriangulated M] {k : Constants} {C d y : ℝ} {row : ℤ → M → D} {σ σ' : Stability D} {τ τ' : Stability M} {E : M}

namespace IsIterated

omit [IsTriangulated D] [IsTriangulated M] in
theorem Z : IsIterated k C row σ τ → ∀ E, τ.Z E = k.prod row σ.Z E := fun ⟨_, i, h⟩ => i.Z h

omit [IsTriangulated D] [IsTriangulated M] in
theorem le : IsIterated k C row σ τ → 4 ≤ C := fun ⟨_, i, _⟩ => i.le

omit [IsTriangulated D] [IsTriangulated M] in
theorem additive {ζ : D → ℂ} : IsIterated k C row σ τ → TriAdditive ζ → TriAdditive (k.prod row ζ) := fun ⟨_, i, _⟩ a =>
  .sum (fun n => .const_mul (fun _ _ _ t => a (i.exact n t)) _) _

end IsIterated
end FormsAsCovers.Shear
