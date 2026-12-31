module
public import AbcConjecture.NumberFields.HallLangStark.ExplicitConstants.BoundedExceptionalForm.Defs

@[expose] public section

noncomputable section

namespace AbcNumberFields.LangStark.HallLangStarkExplicit.Sized

open AbcVojtaHyperbolicity AbcNumberFields.UniformBound IsDedekindDomain NumberField Real Module Height MvPolynomial

def CoeffNormAdd : Prop :=
  ∀ {σ : Type} (P Q : MvPolynomial σ ℤ), coeffNorm (P + Q) ≤ coeffNorm P + coeffNorm Q

def CoeffNormMul : Prop :=
  ∀ {σ : Type} (P Q : MvPolynomial σ ℤ), coeffNorm (P * Q) ≤ coeffNorm P * coeffNorm Q

end AbcNumberFields.LangStark.HallLangStarkExplicit.Sized
