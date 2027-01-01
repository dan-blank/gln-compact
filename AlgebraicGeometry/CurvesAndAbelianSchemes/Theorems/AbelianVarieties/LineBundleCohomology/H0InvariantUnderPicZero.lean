import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CerednikDrinfeld.FakeEllipticCanonicalPolarization
import AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.Schemes.GeometricFibreSectionsIso
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PicZero.TranslateSurjective
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.FibreSections.LocalIsomorphismInvariance
section


open scoped TensorProduct Quaternion
open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry CerednikDrinfeld CerednikDrinfeld.QM NeronModelInfra
  GoodReductionJacobian AlgebraicGeometry.Polarisation

universe u

theorem AlgebraicGeometry.Scheme.Modules.geomFibreH0Finrank_pullback_inv_of_iso
    {S : Type u} [CommRing S] {A A' : Scheme.{u}}
    (f : A ⟶ Spec (CommRingCat.of S)) (f' : A' ⟶ Spec (CommRingCat.of S))
    (e : A ≅ A') (he : e.hom ≫ f' = f) (M : A.Modules)
    (k : Type u) [Field k] (sk : S →+* k) :
    Scheme.Modules.geomFibreH0Finrank f' ((Scheme.Modules.pullback e.inv).obj M) k sk =
      Scheme.Modules.geomFibreH0Finrank f M k sk := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_geomFibreH0Finrank_pullback_inv_of_iso.solution
end
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_geomFibreH0Finrank_tensor_eq_of_inPicZero_of_kernelPts_finite


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"

namespace FibreH0PicZeroInvariance

universe u

variable {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)

noncomputable def cst (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f) : SchemeHomOver f f :=
  ⟨f ≫ x.1, by rw [Category.assoc, x.2, Category.comp_id]⟩

theorem translate_eq (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f) :
    L.translate x = (L.mul f RelativeGroupLaw.idPoint (cst x)).1 := rfl

theorem cst_mul (x y : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f) :
    L.mul f (cst x) (cst y) = cst (L.mul (𝟙 _) x y) := by
  have h := L.mul_natural (𝟙 (Spec (CommRingCat.of R))) f f (Category.comp_id f) x y
  have hx : GoodReductionJacobian.schemeHomOverComp f (Category.comp_id f) x = cst x := Subtype.ext rfl
  have hy : GoodReductionJacobian.schemeHomOverComp f (Category.comp_id f) y = cst y := Subtype.ext rfl
  have hxy : GoodReductionJacobian.schemeHomOverComp f (Category.comp_id f) (L.mul (𝟙 _) x y) = cst (L.mul (𝟙 _) x y) := Subtype.ext rfl
  rw [hx, hy, hxy] at h
  exact h.symm

theorem translate_comp_translate (x y : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f) :
    L.translate x ≫ L.translate y = L.translate (L.mul (𝟙 _) x y) := by
  have h := L.mul_natural f f (L.translate x) (L.translate_over x) RelativeGroupLaw.idPoint (cst y)
  have h1 : GoodReductionJacobian.schemeHomOverComp (L.translate x) (L.translate_over x) RelativeGroupLaw.idPoint =
      L.mul f RelativeGroupLaw.idPoint (cst x) :=
    Subtype.ext (by rw [GoodReductionJacobian.schemeHomOverComp_coe, ← translate_eq]; exact Category.comp_id _)
  have h2 : GoodReductionJacobian.schemeHomOverComp (L.translate x) (L.translate_over x) (cst y) = cst y :=
    Subtype.ext (by rw [GoodReductionJacobian.schemeHomOverComp_coe, cst, ← Category.assoc, L.translate_over])
  rw [h1, h2, L.mul_assoc, cst_mul] at h
  have h' := congrArg Subtype.val h
  rw [GoodReductionJacobian.schemeHomOverComp_coe] at h'
  rw [translate_eq L (L.mul (𝟙 _) x y), ← h']
  rfl

theorem isIso_translate (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) f) : IsIso (L.translate x) :=
  ⟨⟨L.translate (L.inv _ x), by rw [translate_comp_translate, L.mul_inv_cancel, L.translate_one],
    by rw [translate_comp_translate, L.inv_mul_cancel, L.translate_one]⟩⟩

omit L in
theorem locIsoOnBase_of_iso {M M' : A.Modules} (e : M ≅ M') : LocIsoOnBase f M M' :=
  fun _ => ⟨⊤, trivial, ⟨(Scheme.Modules.pullback _).mapIso e⟩⟩

end FibreH0PicZeroInvariance

open FibreH0PicZeroInvariance in
theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (g : ℕ) (hdim : ∀ s : ↥(Spec (CommRingCat.of k)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g)
    (𝓜 : A.Modules) (h𝓜 : Scheme.Modules.IsInvertible 𝓜) (hK : (kernelPts f L 𝓜).Finite)
    (P : A.Modules) (hP : InPicZero f L P)
    (k' : Type) [Field k'] [IsAlgClosed k'] (sk : k →+* k') :
    Scheme.Modules.geomFibreH0Finrank f (𝓜 ⊗ P) k' sk = Scheme.Modules.geomFibreH0Finrank f 𝓜 k' sk := by
  obtain ⟨x, ⟨e⟩⟩ := exists_nonempty_tensor_iso_pullback_translate_of_inPicZero_of_kernelPts_finite
    k f L hc hA 𝓜 h𝓜 hK P hP
  have e' : 𝓜 ⊗ P ≅ (Scheme.Modules.pullback (L.translate x)).obj 𝓜 := β_ 𝓜 P ≪≫ e
  rw [Scheme.Modules.geomFibreH0Finrank_eq_of_locIsoOnBase f (locIsoOnBase_of_iso e') k' sk]
  have := isIso_translate L x
  exact Scheme.Modules.geomFibreH0Finrank_pullback_inv_of_iso f f (asIso (L.translate x)).symm
    (by rw [Iso.symm_hom, asIso_inv, IsIso.inv_comp_eq, L.translate_over]) 𝓜 k' sk
end S_AlgebraicGeometry_Polarisation_geomFibreH0Finrank_tensor_eq_of_inPicZero_of_kernelPts_finite
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.geomFibreH0Finrank_tensor_eq_of_inPicZero_of_kernelPts_finite
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (g : ℕ) (hdim : ∀ s : ↥(Spec (CommRingCat.of k)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g)
    (𝓜 : A.Modules) (h𝓜 : Scheme.Modules.IsInvertible 𝓜) (hK : (kernelPts f L 𝓜).Finite)
    (P : A.Modules) (hP : InPicZero f L P)
    (k' : Type) [Field k'] [IsAlgClosed k'] (sk : k →+* k') :
    Scheme.Modules.geomFibreH0Finrank f (𝓜 ⊗ P) k' sk = Scheme.Modules.geomFibreH0Finrank f 𝓜 k' sk := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_geomFibreH0Finrank_tensor_eq_of_inPicZero_of_kernelPts_finite.solution
end
