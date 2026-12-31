import AbcConjecture.NumberFields.Vojta.Effective.Descent.Statement
import AbcConjecture.NumberFields.TorusDescent.Saturation
import AbcConjecture.NumberFields.RelativeDiscriminant.TorusInequality

noncomputable section
namespace AbcNumberFields.Relative.SystemOfState
open MvPolynomial AbcNumberFields.V AbcNumberFields.V.Four
open AbcNumberFields.V.EffSharp.Adjunction (subst)

variable {k : Type} [Field k] {d N : ℕ} (𝓛 : Locus (Fin d) 0) (a : Fin d → k) (ξ : Fin N → MvPolynomial (Fin d) ℤ)

abbrev NonzeroIndex : Type := {i : Fin N // aeval a (ξ i) ≠ 0}

instance : Fintype (NonzeroIndex a ξ) := Fintype.ofFinite _

variable {𝓛 a}

end AbcNumberFields.Relative.SystemOfState
