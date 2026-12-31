import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Haar.Defs
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.GeometricSide.Defs

noncomputable section
namespace AutomorphicGLn.Family.GeometricSide₂.Cut
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic NumberField MeasureTheory Filter Matrix Module
open scoped ENNReal NNReal

variable {k : Type} [Field k] [NumberField k] {n r s m : ℕ}

variable (k n) in
abbrev RationalMirabolic : Subgroup (G k n) := global k n ⊓ real k n ⊓ MirabolicSubgroup₄ k n

variable (k) in
def Par (e : r + s = n) : Subgroup (G k n) where
  carrier := {a | ∃ h x g, a = block e h x g}
  one_mem' := ⟨1, 0, 1, (block_one e).symm⟩
  mul_mem' := by rintro _ _ ⟨h, x, g, rfl⟩ ⟨h', x', g', rfl⟩; exact ⟨_, _, _, block_mul ..⟩
  inv_mem' := by rintro _ ⟨h, x, g, rfl⟩; exact ⟨_, _, _, block_inv ..⟩

variable (k) in
def Stab (e : r + s = n) : Subgroup (G k n) := RationalMirabolic k n ⊓ Par k e

def move (γ : GL (Fin n) ℚ) (S : Submodule ℚ (Fin n → ℚ)) := S.comap γ.1.vecMulLinear

@[simp] theorem mem_move {γ : GL (Fin n) ℚ} {S x} : x ∈ move γ S ↔ x ᵥ* γ.1 ∈ S := Iff.rfl

@[simp] theorem move_one (S : Submodule ℚ (Fin n → ℚ)) : move 1 S = S := by ext; simp

variable [IsImaginaryQuadratic k]

variable (e : r + (m + 1) = n)

end AutomorphicGLn.Family.GeometricSide₂.Cut
