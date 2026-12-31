import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.ArchimedeanTestFunction.Minors

noncomputable section
namespace AutomorphicGLn.Family.Ground
open MvPolynomial ComplexConjugate
open Matrix (single unitaryGroup)

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Pol (n : ℕ) := MvPolynomial (Fin n × Fin n) ℂ

variable {n : ℕ} {Y κ : Mat n} {a b : Fin n}

def ev (g : Mat n) : Pol n →ₐ[ℂ] ℂ := aeval fun x => g x.1 x.2

@[simp] theorem ev_X (g : Mat n) (x) : ev g (X x) = g x.1 x.2 := aeval_X _ _

def topPol (n : ℕ) : Pol n := top (.of fun i j => X (i, j))

@[simp] theorem ev_topPol (g : Mat n) : ev g (topPol n) = top g :=
  (map_top (ev g).toRingHom _).trans (by congr 1; ext; simp)

variable {p : ℕ+ → Pol n}

end AutomorphicGLn.Family.Ground
