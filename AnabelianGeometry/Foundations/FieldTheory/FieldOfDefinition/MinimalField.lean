import Mathlib
import AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors

noncomputable section
open Classical

namespace PadicSections.G.ThetaVarieties

namespace MinimalFieldOfDefinition

variable {Ω : Type} [Field Ω] {n : ℕ}

def Inj (U : Submodule Ω (Fin n → Ω)) (P : Finset (Fin n)) : Prop :=
  ∀ u ∈ U, (∀ i ∈ P, u i = 0) → u = 0

theorem uniq {U : Submodule Ω (Fin n → Ω)} {P : Finset (Fin n)} (hP : Inj U P)
    {v w : Fin n → Ω} (hv : v ∈ U) (hw : w ∈ U) (h : ∀ i ∈ P, v i = w i) : v = w := by
  have := hP (v - w) (U.sub_mem hv hw) (fun i hi => by simp [h i hi])
  exact sub_eq_zero.1 this

end MinimalFieldOfDefinition

end PadicSections.G.ThetaVarieties
