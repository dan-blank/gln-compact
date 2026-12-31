import AnabelianGeometry.Foundations.Statements.KummerTheory.LocalCharacters
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.LocalizedPolynomialRing

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots StableImageTrace

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p]
abbrev G2 : Type := Matrix.GeneralLinearGroup (Fin 2) (EllAdicAlgClosure l)
variable (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (r₀ : 𝒪 →+* kF (K := K) p) (θ : kF (K := K) p →*₀ EllAdicAlgClosure l) {s : ℕ}
def hs {R : Type} [CommRing R] (t d : R) : ℕ → R
  | 0 => 1
  | 1 => t
  | k + 2 => t * hs t d (k + 1) - d * hs t d k
end AffineCurveCorrespondences
end G
end PadicSections
