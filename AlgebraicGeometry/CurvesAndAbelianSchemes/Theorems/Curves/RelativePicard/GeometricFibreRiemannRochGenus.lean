import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.ChartSections
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.CurveModel.GenusUniqueness
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RiemannRoch.GenusIsomorphismInvariance
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.SmoothCurves.FunctionFieldOfIsomorphism
namespace FermatProofs.S_AlgebraicGeometry_RelPicard_HasChartSections_forall_geometricFibre_riemannRoch_imp_eq


universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra AlgebraicCurve

theorem solution
    {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (CommRingCat.of R)}
    {n g r : ℕ} {γ : Fin n → Fin (r - g) → SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c}
    (hγ : HasChartSections c γ) :
    ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
      (L : Type u) [Field L] [Algebra k L] (M : CurveModel k L) (e : M.C ≅ pullback c s)
      (_ : e.hom ≫ pullback.snd c s = M.toBase) (Kc : Divisor k L) (g' : ℕ),
      (∀ D : Divisor k L, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g') → g' = g := by
  intro k _ _ s L _ _ M e he Kc g' hRR
  obtain ⟨L₀, iF, iA, M₀, e₀, he₀, ⟨Kc₀, hRR₀⟩, -⟩ := hγ k s

  have h1 : g' = functionFieldGenus k L := CurveModel.eq_functionFieldGenus_of_forall_ell_sub_ell_eq M hRR
  have h0 : g = functionFieldGenus k L₀ := CurveModel.eq_functionFieldGenus_of_forall_ell_sub_ell_eq M₀ hRR₀

  have hφ : (e ≪≫ e₀.symm).hom ≫ M₀.toBase = M.toBase := by
    rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, ← he₀, e₀.inv_hom_id_assoc, he]
  obtain ⟨ψ⟩ := AlgebraicCurve.nonempty_algEquiv_functionField_of_iso M.toBase M₀.toBase (e ≪≫ e₀.symm) hφ

  let := M.functionFieldAlgebra
  let := M₀.functionFieldAlgebra
  have σ : L ≃ₐ[k] L₀ := (M.functionFieldAlgEquiv.trans ψ).trans M₀.functionFieldAlgEquiv.symm
  rw [h1, h0]
  exact functionFieldGenus_eq_of_algEquiv σ
end S_AlgebraicGeometry_RelPicard_HasChartSections_forall_geometricFibre_riemannRoch_imp_eq
end FermatProofs
section


universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra AlgebraicCurve
theorem AlgebraicGeometry.RelPicard.HasChartSections.forall_geometricFibre_riemannRoch_imp_eq
    {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (CommRingCat.of R)}
    {n g r : ℕ} {γ : Fin n → Fin (r - g) → SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c}
    (hγ : HasChartSections c γ) :
    ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
      (L : Type u) [Field L] [Algebra k L] (M : CurveModel k L) (e : M.C ≅ pullback c s)
      (_ : e.hom ≫ pullback.snd c s = M.toBase) (Kc : Divisor k L) (g' : ℕ),
      (∀ D : Divisor k L, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g') → g' = g := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_RelPicard_HasChartSections_forall_geometricFibre_riemannRoch_imp_eq.solution
end
