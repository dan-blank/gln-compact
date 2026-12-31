import Mathlib.Data.Rat.Star
import AbelianVarieties.MumfordTate.ThetaModels.Foundations.Galois.Embedding
import AbelianVarieties.MumfordTate.ThetaModels.Foundations.Height.SmallGenerator
import AbelianVarieties.MumfordTate.ThetaModels.Foundations.ThetaFunction.FrobeniusBasis
import AbelianVarieties.MumfordTate.ThetaModels.Foundations.ThetaFunction.SectionSpace
import AbelianVarieties.MumfordTate.ThetaModels.Foundations.ThetaFunction.SymplecticChange

section

section
open Abc.Galois Abc.HeightBound
open Module Matrix

open scoped InnerProductSpace
noncomputable section
namespace Abc.ThetaFunction

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : AlgNumberField} [NumberField M] {e : AlgebraicNumbers →+* ℂ} {ε : ℚ →
    AlgebraicNumbers}

structure ThetaModel (M : AlgNumberField) (e : AlgebraicNumbers →+* ℂ) (ε : ℚ →
    AlgebraicNumbers) (n : Type) [Fintype n] [DecidableEq n] where
  θ : RatVector n → AlgebraicNumbers
  Φ : AbsGalois M →* AddMonoid.End (RatVector n ⧸ integralLattice n)
  Ω : Matrix n n ℂ
  c : ℂ
  av : IsAlgebraicTheta ε θ Φ
  md : IsComplexModel e Ω c ε θ

end Abc.ThetaFunction

end

end

end
