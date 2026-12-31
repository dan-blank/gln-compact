import Mathlib
import AnabelianGeometry.Foundations.FieldTheory.LinearDisjointness.FreeImpliesDisjoint
import AnabelianGeometry.Foundations.FieldTheory.LinearDisjointness.IndependentFamilies
import AnabelianGeometry.Foundations.Curves.GenericValues.Main

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

section
variable {Ω : Type} [Field Ω]

theorem isAlgebraic_of_range_le {T U : Type} [CommRing T] [CommRing U] [Algebra T Ω] [Algebra U Ω]
    (hU : Function.Injective (algebraMap U Ω)) (hTi : Function.Injective (algebraMap T Ω))
    (hT : ∀ r : T, ∃ u : U, algebraMap U Ω u = algebraMap T Ω r) {a : Ω} (ha : IsAlgebraic T a) :
    IsAlgebraic U a := by
  let f : T → U := fun r => Classical.choose (hT r)
  have hf : ∀ r, algebraMap U Ω (f r) = algebraMap T Ω r := fun r => Classical.choose_spec (hT r)
  let φ : T →+* U :=
    { toFun := f
      map_one' := hU (by rw [hf, map_one, map_one])
      map_mul' := fun a b => hU (by rw [hf, map_mul, map_mul, hf, hf])
      map_zero' := hU (by rw [hf, map_zero, map_zero])
      map_add' := fun a b => hU (by rw [hf, map_add, map_add, hf, hf]) }
  let _ : Algebra T U := φ.toAlgebra
  have : IsScalarTower T U Ω := IsScalarTower.of_algebraMap_eq fun r => (hf r).symm
  have hinj : Function.Injective (algebraMap T U) := by
    intro a b hab
    apply hTi
    rw [← hf a, ← hf b]
    exact congrArg (algebraMap U Ω) hab
  exact ha.extendScalars hinj

end

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)

theorem exists_nonconstant (h : C.IsCurveModel) : ∃ u ∈ C.F₀, u ∉ Set.range (algebraMap Ω C.F) := by
  by_contra hc
  push Not at hc
  obtain ⟨x, hx, -⟩ := h.1.2.1
  have hle : C.FunctionSubfieldOver ⊤ ≤ (algebraMap Ω C.F).fieldRange := by
    refine Subfield.closure_le.mpr ?_
    rintro y (hy | ⟨a, -, rfl⟩)
    · exact hc y hy
    · exact ⟨a, rfl⟩
  have hx' : x ∈ C.FunctionSubfieldOver ⊤ := by rw [h.2.2.2.2.1]; trivial
  obtain ⟨a, rfl⟩ := hle hx'
  exact hx (isAlgebraic_algebraMap a)

end

end PadicSections.G
