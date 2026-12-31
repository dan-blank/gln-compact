import Mathlib

open AlgebraicGeometry AlgebraicTopology CategoryTheory

universe u
noncomputable section
namespace Weil

variable {R : Subring ℂ} (Y : Over (Spec (.of R)))

def ComplexPoints : Type := .mk (Spec.map (CommRingCat.ofHom R.subtype)) ⟶ Y

instance : TopologicalSpace (ComplexPoints Y) := .generateFrom
  {W | ∃ (U : Y.left.Opens) (s : Γ(Y.left, U)) (V : Set ℂ), IsOpen V ∧
    W = {y | ∃ h : ⊤ ≤ y.left ⁻¹ᵁ U, (Scheme.ΓSpecIso (.of ℂ)).hom (y.left.appLE U ⊤ h s) ∈ V}}

end Weil
open Weil
