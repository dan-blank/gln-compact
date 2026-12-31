import Mathlib
import AnabelianGeometry.Foundations.AbelianVarieties.EquivariantJacobianMaps.ComposedMorphism

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section R

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem sub_mem_prin_of_cl_eq {C' : Cv k Ω} {T' : ThetaVarietyData k Ω} {Φ' : C'.Frm} {d' : C'.Dv → Ω}
    {η' : ↥(B.DegreeZeroDivisors Ω C'.F) →+ Additive Ωˣ} {i' : T'.M ≃+ ↥(B.DegreeZeroDivisors Ω C'.F)}
    (hJ' : C'.IsJacobianData (k0 k k Ω) T' Φ' d' η' i') (X Y : T'.M) (h : ZarhinThetaJacobians.cl T' X = ZarhinThetaJacobians.cl T' Y) :
    (i' X : C'.Dv) - (i' Y : C'.Dv) ∈ B.Prin Ω C'.F := by
  have h1 : X - Y ∈ T'.Λ := (QuotientAddGroup.eq_iff_sub_mem).1 h
  have := (hJ'.2.2.2.2.1 _).mp h1
  simpa [map_sub] using this

end R

end PadicSections.G.Mv
