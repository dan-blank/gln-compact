import Mathlib

noncomputable section
namespace AutomorphicGLn.Converse.Frobenius
open Polynomial Filter

abbrev TranslationCombination := AddMonoidAlgebra ℂ ℝ

def δ (y : ℝ) : TranslationCombination := .of ℂ ℝ (.ofAdd y)

@[simp] theorem δ_zero : δ 0 = 1 := map_one _

def act : TranslationCombination →ₐ[ℂ] Module.End ℂ (ℝ → ℂ) :=
  AddMonoidAlgebra.lift ℂ _ ℝ
    { toFun y := LinearMap.funLeft ℂ ℂ (· + y.toAdd)
      map_one' := LinearMap.ext fun f => funext fun x => by simp
      map_mul' a b := LinearMap.ext fun f => funext fun x => by simp [add_assoc] }

variable {ρ c c' κ κ' : ℝ} {f h : ℝ → ℂ} {P Q : ℂ[X]} {α : ℂ}

@[simp] theorem act_δ (y : ℝ) (f : ℝ → ℂ) : act (δ y) f = fun x => f (x + y) := by
  rw [act, δ, AddMonoidAlgebra.lift_of]; rfl

def op : ℂ[X] →ₐ[ℂ] Module.End ℂ (ℝ → ℂ) := act.comp (aeval (δ 1))

@[simp] theorem op_X (f : ℝ → ℂ) : op X f = fun x => f (x + 1) := by simp [op]

@[simp] theorem op_C (α : ℂ) (f : ℝ → ℂ) : op (C α) f = α • f := LinearMap.congr_fun (op.commutes α) f

end AutomorphicGLn.Converse.Frobenius
