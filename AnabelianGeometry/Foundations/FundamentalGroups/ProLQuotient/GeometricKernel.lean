import Mathlib
import AnabelianGeometry.Foundations.Valuations.OrderBounds.AtPoint
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs
import AnabelianGeometry.Foundations.Assembly.Reconstruction.Main

namespace PadicSections
namespace G
namespace GenusOneFunctionField

noncomputable section

def GeometricProLKernel (p l : ℕ) (L : Type) [Field L] (S : Set (ValuationSubring L)) : Subgroup (HE.GK L) := ⨅ U ∈ {U : Subgroup (HE.GK L) | IsOpen (U : Set (HE.GK L)) ∧ U.Normal ∧
  (∀ h : HE.GK L, (∀ c ∈ HE.kSet (K := L) p, h c = c) → ∃ e : ℕ, h ^ l ^ e ∈ U) ∧ ∀ w i, HE.below w ∉ S → HE.InertAt i w → i ∈ U}, U
instance NSNormal (p l : ℕ) (L : Type) [Field L] (S : Set (ValuationSubring L)) : (GeometricProLKernel p l L S).Normal := by
  constructor
  intro n hn g
  simp only [GeometricProLKernel, Subgroup.mem_iInf] at hn ⊢
  intro U hU
  exact hU.2.1.conj_mem n (hn U hU) g
end

end GenusOneFunctionField
end G
end PadicSections
