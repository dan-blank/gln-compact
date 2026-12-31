import Mathlib
import AnabelianGeometry.Foundations.FieldTheory.FieldMapGluing.ConstantRatio
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.CharTwo

namespace PadicSections
namespace G

section
variable {A₂ F₂ A₁ F₁ : Type} [CommRing A₂] [Field F₂] [Algebra A₂ F₂] [CommRing A₁] [Field F₁]
  [Algebra A₁ F₁]

structure CompatibleLayerMapData (al : (F₂ ≃ₐ[A₂] F₂) ≃* (F₁ ≃ₐ[A₁] F₁)) : Type 1 where
  ι : Type
  L : ι → Subfield F₂
  th : ∀ i, L i →+* F₁
  kc : Subfield F₁
  stab : ∀ (g : F₂ ≃ₐ[A₂] F₂) i x, x ∈ L i → g x ∈ L i
  dir : ∀ i j, ∃ k, L i ≤ L k ∧ L j ≤ L k
  cover : ∀ x : F₂, ∃ i, x ∈ L i
  surj : ∀ y : F₁, ∃ i, ∃ x : L i, th i x = y
  nc : ∀ i, ∃ h : L i, th i h ∉ kc
  same : ∀ i j (hij : L i ≤ L j) (h : L i), ∃ c ∈ kc, th j ⟨h, hij h.2⟩ = c * th i h
  geo : ∀ (g : F₂ ≃ₐ[A₂] F₂) i (x : L i),
    ∃ c ∈ kc, al g (th i x) = c * th i ⟨g x, stab g i x x.2⟩

noncomputable def CompatibleLayerMapData.res {al : (F₂ ≃ₐ[A₂] F₂) ≃* (F₁ ≃ₐ[A₁] F₁)} (D : CompatibleLayerMapData al)
    (g : F₂ ≃ₐ[A₂] F₂) (i : D.ι) : D.L i →+* D.L i where
  toFun x := ⟨g x, D.stab g i x x.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

theorem CompatibleLayerMapData.compat {al : (F₂ ≃ₐ[A₂] F₂) ≃* (F₁ ≃ₐ[A₁] F₁)} (D : CompatibleLayerMapData al)
    (i j : D.ι) (hij : D.L i ≤ D.L j) (h : D.L i) : D.th j ⟨h, hij h.2⟩ = D.th i h := by
  have e := endSame_eq D.kc ((D.th j).comp (Subfield.inclusion hij)) (D.th i) (D.nc i)
    (fun h => D.same i j hij h)
  exact RingHom.congr_fun e h

end
end G
end PadicSections
