import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.Foundations.GaloisRepresentations.ArtinSystems.GroupStatement

namespace PadicSections.G.GeometricGaloisSubgroup

open PadicSections.G.RepresentationTraceConjugacy PadicSections.G.ProfiniteSystemConjugacy HE

def GeometricGaloisSubgroup₅ (L : Type) [Field L] (p : ℕ) : Subgroup (GK L) where
  carrier := {g | ∀ x ∈ kSet (K := L) p, g x = x}
  mul_mem' := by
    intro a b ha hb x hx
    show a (b x) = x
    rw [hb x hx, ha x hx]
  one_mem' := by intro x _; rfl
  inv_mem' := by
    intro a ha x hx
    have h := ha x hx
    show a.symm x = x
    conv_lhs => rw [← h]
    exact a.symm_apply_apply x

end PadicSections.G.GeometricGaloisSubgroup
