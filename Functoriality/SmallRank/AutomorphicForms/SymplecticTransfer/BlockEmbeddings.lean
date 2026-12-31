import Functoriality.SmallRank.PadicGroups.LocalLanglands.InductionInStages
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
open Matrix PiTensorProduct Function
open scoped Classical TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.Lt
section ext
variable {κ ι A : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] [CommRing A] (e : κ ↪ ι)
variable (A) in
def inc : Matrix ι κ A := of fun x a => if x = e a then 1 else 0
theorem inc_inc : (inc A e)ᵀ * inc A e = (1 : Matrix κ κ A) := by
  ext a b; simp [inc, mul_apply, one_apply, eq_comm]
def ext : Matrix κ κ A →* Matrix ι ι A where
  toFun h := inc A e * h * (inc A e)ᵀ + (1 - inc A e * (inc A e)ᵀ)
  map_one' := by simp
  map_mul' g h := by
    have k : ∀ M : Matrix κ ι A, (inc A e)ᵀ * (inc A e * M) = M := fun M => by
      rw [← Matrix.mul_assoc, inc_inc, Matrix.one_mul]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, k,
      Matrix.one_mul, Matrix.mul_one]
    abel
theorem blockExtension_apply_embedding (h : Matrix κ κ A) (a b) : ext e h (e a) (e b) = h a b := by
  simp [ext, inc, mul_apply, one_apply]
theorem ext_l (h : Matrix κ κ A) {x} (hx : x ∉ Set.range e) (y) : ext e h x y = (1 : Matrix ι ι A) x y := by
  have : ∀ a, x ≠ e a := fun a c => hx ⟨a, c.symm⟩
  simp [ext, inc, mul_apply, this]
theorem ext_r (h : Matrix κ κ A) (x) {y} (hy : y ∉ Set.range e) : ext e h x y = (1 : Matrix ι ι A) x y := by
  have : ∀ a, y ≠ e a := fun a c => hy ⟨a, c.symm⟩
  simp [ext, inc, mul_apply, this]
theorem ext_T (h : Matrix κ κ A) : (ext e h)ᵀ = ext e hᵀ := by
  simp [ext, transpose_add, transpose_sub, Matrix.mul_assoc]
end ext
end AutomorphicRepresentationsGL.Lt
