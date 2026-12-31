import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.IntervalsDualSums

noncomputable section
namespace AutomorphicGLn.Converse
open AutomorphicGLn.Statement MvPolynomial ComplexConjugate Finset

variable {k : Type} [Field k]

def lin (I : Finset (Power k)) (u : Power k → ℂ) : Poly k := ∑ n ∈ I, C (u n) * X n

section
variable (I : Finset (Power k)) (u a : Power k → ℂ)

@[simp] theorem eval_lin : eval a (lin I u) = ∑ n ∈ I, u n * a n := by simp [lin]

end

variable [NumberField k]

def conjPoly : Poly k →+* Poly k := eval₂Hom (C.comp conj) fun n => X (conjPower n)

@[simp] theorem conjPoly_C (a : ℂ) : conjPoly (C a : Poly k) = C (conj a) := by simp [conjPoly]

@[simp] theorem conjPoly_X (n : Power k) : conjPoly (X n) = X (conjPower n) := by simp [conjPoly]

variable (F : Forms k) (K N : ℕ) (ex : Finset ℕ)

end AutomorphicGLn.Converse
