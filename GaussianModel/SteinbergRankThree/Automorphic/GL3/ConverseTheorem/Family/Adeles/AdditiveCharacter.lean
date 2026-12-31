import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Adeles.Quadratic

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField IsDedekindDomain MeasureTheory Filter Topology
open RingAux

variable {k : Type} [Field k] [NumberField k]
  {x y : Adele k} {q q' : ℕ} {v w : Place k}
variable [IsImaginaryQuadratic k]

variable {p₀ : ℕ} {ψ : AddChar (Adele k) Circle}

omit [IsImaginaryQuadratic k] in
theorem IsChar.eq_one (hψ : IsChar p₀ ψ) (h : IsMul p₀ x) (h' : x.1.im = 0) : ψ x = 1 := by
  obtain ⟨c, -, hc⟩ := hψ.infinite
  have := (hψ.conductor (0, x.2) rfl).1 h 1 isInt_one
  rw [mul_one] at this
  rw [show x = (x.1, 0) + (0, x.2) by simp, ψ.map_add_eq_mul, this, hc, h']; simp

end AutomorphicGLn.Family
