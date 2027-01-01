import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PicZero.NegationPullbackTensorDual
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PicZero.TranslateSurjective
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MultiplicationMap.JacobianDivisibilityOfPoints
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.TranslateByTwoTorsion
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_exists_inPicZero_isSymmetric_tensor_of_kernelPts_finite


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation CerednikDrinfeld.QM"

namespace SymmetricPicZeroTwist

universe u

theorem locIsoOnBase_of_iso {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    {M M' : A.Modules} (e : M ≅ M') : LocIsoOnBase f M M' :=
  fun _ => ⟨⊤, trivial, ⟨(Scheme.Modules.pullback _).mapIso e⟩⟩

noncomputable def dualTensorIso {X : Scheme.{u}} {M : X.Modules} (hM : Scheme.Modules.IsInvertible M) :
    Scheme.Modules.dual M ⊗ M ≅ 𝟙_ X.Modules :=
  β_ _ _ ≪≫ (hM.dual_monoidalV2).2.some

end SymmetricPicZeroTwist

open SymmetricPicZeroTwist in
theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (g : ℕ) (hdim : ∀ s : ↥(Spec (CommRingCat.of k)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g)
    (𝓜 : A.Modules) (h𝓜 : Scheme.Modules.IsInvertible 𝓜) (hK : (kernelPts f L 𝓜).Finite) :
    ∃ Q : A.Modules, InPicZero f L Q ∧ IsSymmetric f L (𝓜 ⊗ Q) := by

  have hR := inPicZero_pullback_negMor_tensor_dual k f L hc hA 𝓜 h𝓜
  obtain ⟨y, hy⟩ := exists_nonempty_tensor_iso_pullback_translate_of_inPicZero_of_kernelPts_finite
    k f L hc hA 𝓜 h𝓜 hK _ hR

  obtain ⟨x, hx⟩ := AbelianSchemePropertyBundle.exists_nsmulPt_eq_of_isAlgClosed_of_isCommutative
    k L hc hA 2 two_ne_zero y

  obtain ⟨⟨eσ⟩, -⟩ := nonempty_iso_and_nonempty_iso_pullback_translate_of_nsmulPt_two k f L hc hA 𝓜 h𝓜 x y hx hy
  refine ⟨(Scheme.Modules.pullback (L.translate x)).obj 𝓜 ⊗ Scheme.Modules.dual 𝓜,
    inPicZero_pullback_translate_tensor_dual k f L hc hA 𝓜 h𝓜 x, ?_⟩

  have e1 : 𝓜 ⊗ ((Scheme.Modules.pullback (L.translate x)).obj 𝓜 ⊗ Scheme.Modules.dual 𝓜) ≅
      (Scheme.Modules.pullback (L.translate x)).obj 𝓜 :=
    β_ _ _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (dualTensorIso h𝓜) ≪≫ ρ_ _
  exact locIsoOnBase_of_iso ((Scheme.Modules.pullback (negMor f L)).mapIso e1 ≪≫ eσ ≪≫ e1.symm)
end S_AlgebraicGeometry_Polarisation_exists_inPicZero_isSymmetric_tensor_of_kernelPts_finite
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.exists_inPicZero_isSymmetric_tensor_of_kernelPts_finite
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
    (g : ℕ) (hdim : ∀ s : ↥(Spec (CommRingCat.of k)), topologicalKrullDim ↥(f.base ⁻¹' {s}) = g)
    (𝓜 : A.Modules) (h𝓜 : Scheme.Modules.IsInvertible 𝓜) (hK : (kernelPts f L 𝓜).Finite) :
    ∃ Q : A.Modules, InPicZero f L Q ∧ IsSymmetric f L (𝓜 ⊗ Q) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_exists_inPicZero_isSymmetric_tensor_of_kernelPts_finite.solution
end
