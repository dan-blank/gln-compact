module
public import Mathlib.Computability.Partrec
public import AbcConjecture.NumberFields.UniformBoundedness.Defs
public import AbcConjecture.NumberFields.Vojta.Effective.Bound

@[expose] public section

noncomputable section

namespace AbcNumberFields.LangStark.HallLangStarkExplicit.Sized

open AbcVojtaHyperbolicity AbcNumberFields.UniformBound IsDedekindDomain NumberField Real Module Height MvPolynomial

def coeffNorm {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

end AbcNumberFields.LangStark.HallLangStarkExplicit.Sized
