import AbelianVarieties.ThetaFunctions.Algebraization.Coordinates

namespace ThetaAlgebraization

open CategoryTheory AlgebraicGeometry Limits MvPolynomial Five ThetaGeometricPoints
variable {K Ω : Type} [Field K] [Field Ω] {X T : Over (Spec (.of K))} {e : K →+* Ω} {S : Set (spec e ⟶ T)}
namespace AlgebraizationMorphisms

section
variable {R R' : Type} [CommRing R] [CommRing R'] {Y : Scheme.{0}} {U V : Y.Opens} {P : Spec (.of R) ⟶ Y}

noncomputable def evH (P : Spec (.of R) ⟶ Y) (h : ⊤ ≤ P ⁻¹ᵁ U) : Γ(Y, U) ⟶ .of R :=
  P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom

theorem ev_eq (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) : ev P U s = evH P h s := dif_pos h

theorem ev_res (i : V ≤ U) (h : ⊤ ≤ P ⁻¹ᵁ V) (s : Γ(Y, U)) :
    ev P V (Y.presheaf.map (homOfLE i).op s) = ev P U s := by
  have h' : ⊤ ≤ P ⁻¹ᵁ U := fun x hx => i (h hx)
  rw [ev_eq h, ev_eq h', evH, evH, ← P.map_appLE h (homOfLE i).op]
  rfl

end

section
variable {Y : Scheme.{0}} {U : Y.Opens} {P : Spec (.of Ω) ⟶ Y} {M : Set (Spec (.of Ω) ⟶ Y)}

theorem le_iff : ⊤ ≤ P ⁻¹ᵁ U ↔ P default ∈ U :=
  ⟨fun h => h (Set.mem_univ _), fun h x _ => by rwa [Subsingleton.elim x default]⟩

theorem ev_ne (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) : ⊤ ≤ P ⁻¹ᵁ Y.basicOpen s ↔ ev P U s ≠ 0 := by
  have e := Scheme.basicOpen_appLE P ⊤ U h s
  rw [top_inf_eq] at e
  rw [← e, ev, dif_pos h]
  refine ⟨fun a z => ?_, fun a => ?_⟩
  · rw [map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso _).1] at z
    rw [z, Scheme.basicOpen_zero] at a
    exact a (Set.mem_univ default)
  · exact (Scheme.basicOpen_of_isUnit _ ((isUnit_map_iff
      (Scheme.ΓSpecIso (.of Ω)).commRingCatIsoToRingEquiv _).1 (IsUnit.mk0 _ a))).ge

end

end AlgebraizationMorphisms

open AlgebraizationMorphisms

end ThetaAlgebraization
