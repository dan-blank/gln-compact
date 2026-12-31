import ArtinConjecture.SolubleLayers.TwistPolynomials.SkewPairs.FormalCurves
import ArtinConjecture.SolubleLayers.TwistPolynomials.Basic
namespace ArtinSoluble.G.Base
open Matrix Charts TrivSqZeroExt

variable {K ι Z τ : Type} [Field K] [Fintype ι] [DecidableEq ι] [Fintype Z] [DecidableEq Z] {c : ι → ι} {cZ : Z → Z}

def bar : DualNumber K →ₐ[K] DualNumber K := TrivSqZeroExt.map (-LinearMap.id)

@[simp] theorem fst_bar (x : DualNumber K) : (bar x).fst = x.fst := by simp [bar]
@[simp] theorem snd_bar (x : DualNumber K) : (bar x).snd = -x.snd := by simp [bar]
@[simp] theorem bar_bar (x : DualNumber K) : bar (bar x) = x := by ext <;> simp

end ArtinSoluble.G.Base
