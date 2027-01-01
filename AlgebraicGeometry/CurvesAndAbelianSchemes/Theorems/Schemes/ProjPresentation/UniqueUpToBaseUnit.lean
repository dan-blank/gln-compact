import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.UniqueUpToUnit
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_unit_appTop_smul_eq_of_toProj_eq_of_bijective


universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem solution
    {R : Type u} [CommRing R] {X : Scheme.{u}} {M : X.Modules} {f : X ⟶ Spec (.of R)} {N : ℕ}
    (P P' : M.ProjPresentation f N) (h : P.toProj = P'.toProj)
    (hΓ : Function.Bijective fun r : R => f.appTop ((Scheme.ΓSpecIso (.of R)).inv r)) :
    ∃ c : Rˣ, ∀ i : Fin (N + 1), P'.σ i = (f.appTop ((Scheme.ΓSpecIso (.of R)).inv (c : R))) • P.σ i := by
  obtain ⟨u, hu⟩ := AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_unit_smul_eq_of_toProj_eq P P' h
  let φ : R →+* Γ(X, ⊤) := f.appTop.hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom
  have hφ : Function.Bijective φ := hΓ
  let e : R ≃+* Γ(X, ⊤) := RingEquiv.ofBijective φ hφ
  refine ⟨Units.map (e.symm : Γ(X, ⊤) ≃+* R).toRingHom.toMonoidHom u, fun i => ?_⟩
  rw [hu i]
  congr 1
  show (u : Γ(X, ⊤)) = φ (e.symm (u : Γ(X, ⊤)))
  exact (e.apply_symm_apply (u : Γ(X, ⊤))).symm
end S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_unit_appTop_smul_eq_of_toProj_eq_of_bijective
end FermatProofs
section


universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.ProjPresentation.exists_unit_appTop_smul_eq_of_toProj_eq_of_bijective
    {R : Type u} [CommRing R] {X : Scheme.{u}} {M : X.Modules} {f : X ⟶ Spec (.of R)} {N : ℕ}
    (P P' : M.ProjPresentation f N) (h : P.toProj = P'.toProj)
    (hΓ : Function.Bijective fun r : R => f.appTop ((Scheme.ΓSpecIso (.of R)).inv r)) :
    ∃ c : Rˣ, ∀ i : Fin (N + 1), P'.σ i = (f.appTop ((Scheme.ΓSpecIso (.of R)).inv (c : R))) • P.σ i := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_exists_unit_appTop_smul_eq_of_toProj_eq_of_bijective.solution
end
