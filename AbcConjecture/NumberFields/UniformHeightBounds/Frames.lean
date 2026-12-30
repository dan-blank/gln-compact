import AbcConjecture.NumberFields.UniformHeightBounds.Stages
import AbcConjecture.NumberFields.Vojta.GaussMap.Statement

noncomputable section
namespace AbcNumberFields.Family
open GaussHyp AbcVojtaHyperbolicity NumberField Height MvPolynomial Module V V.Gauss

def ExplicitBoundsOfGaussBound : Prop := ∀ poles 𝒟 e B C, GaussBound poles 𝒟 e B C →
  AmpleBound poles 𝒟 (slope e) (lift e B) (lift e C) ∧ PlaneBound poles 𝒟 (slope e) (lift e B) (lift e C)

theorem effective_of (named : ExplicitBoundsOfGaussBound) (plain : GaussBoundOfWith) (comp : ComputableBounds) (h : GaussEff) :
    Effective :=
  let ⟨e, C, he, hC, hG⟩ := h
  ⟨_, _, (comp e C he hC).1, (comp e C he hC).2, named _ _ _ _ _ (plain e C hG)⟩

end AbcNumberFields.Family
