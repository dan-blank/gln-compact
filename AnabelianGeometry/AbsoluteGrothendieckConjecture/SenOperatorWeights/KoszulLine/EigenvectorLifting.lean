import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.Exponentials

namespace AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine
open Polynomial
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

theorem k1_pow_eig (B : Module.End K W) (y : W) (w : K) (hy : B y = w • y) (n : ℕ) :
    (B ^ n) y = w ^ n • y := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hy, smul_smul, ← pow_succ]

theorem k1_aeval_eig (B : Module.End K W) (y : W) (w : K) (hy : B y = w • y) (P : K[X]) :
    aeval B P y = P.eval w • y := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, LinearMap.add_apply, hP, hQ, eval_add, add_smul]
  | monomial n c =>
    simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, k1_pow_eig B y w hy,
      smul_smul, eval_monomial]

end AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine
