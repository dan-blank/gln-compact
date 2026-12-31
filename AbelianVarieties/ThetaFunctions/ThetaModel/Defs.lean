import AbelianVarieties.ThetaFunctions.ThetaModels.Defs
import AbelianVarieties.ThetaFunctions.Exponential.EtaleChart
import AbelianVarieties.ThetaFunctions.FieldEmbeddings.AlgebraicClosure

open Module Matrix AnalyticThetaSeries.K ThetaAlgebraization ConjugateThetaModels
open Five hiding Qb
open ThetaFieldEmbedding (Qb)
open scoped InnerProductSpace
noncomputable section
namespace ThetaUniformization

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : Fld} [NumberField M] {e : Qb →+* ℂ} {ε : ℚ → Qb}

structure Ab (M : Fld) (e : Qb →+* ℂ) (ε : ℚ → Qb) (n : Type) [Fintype n] [DecidableEq n] where
  θ : RationalVectorPair n → Qb
  Φ : Gal M →* AddMonoid.End (RationalVectorPair n ⧸ IntegralVectors₂ n)
  Ω : Matrix n n ℂ
  c : ℂ
  av : AlgebraicThetaWithGaloisLaw ε θ Φ
  md : ComplexPlaceModel e Ω c ε θ

omit [Fintype n] [DecidableEq n] in
theorem re_smul (t : ℚ) (a : RationalVectorPair n) : re (t • a) = (t : ℝ) • re a := by ext <;> simp [re]

end ThetaUniformization

end
