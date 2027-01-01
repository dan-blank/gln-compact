import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechFiniteness.LocallyTrivial
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianBaseChangeToField
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisationRosati
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_finite_sections_pullback_fst_of_abelianSchemePropertyBundle


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation"
theorem solution
    (k : Type) [Field k] {A : Scheme} (f : A ⟶ Spec (CommRingCat.of k)) (hA : AbelianSchemePropertyBundle k f)
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M) (k' : Type) [Field k'] (sk : k →+* k') :
    letI : Algebra k' Γ(Limits.pullback f (Spec.map (CommRingCat.ofHom sk)), ⊤) :=
      ((Scheme.ΓSpecIso (.of k')).inv ≫
        (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom sk))).appLE ⊤ ⊤ le_top).hom.toAlgebra
    letI : Module k' Γ((Scheme.Modules.pullback (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom sk)))).obj M, ⊤) :=
      Module.compHom _ (algebraMap k' Γ(Limits.pullback f (Spec.map (CommRingCat.ofHom sk)), ⊤))
    Module.Finite k' Γ((Scheme.Modules.pullback (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom sk)))).obj M, ⊤) := by

  let g := Spec.map (CommRingCat.ofHom sk)
  let X := Limits.pullback f g
  let π : X ⟶ Spec (CommRingCat.of k') := Limits.pullback.snd f g
  let p₁ : X ⟶ A := Limits.pullback.fst f g
  let M' : X.Modules := (Scheme.Modules.pullback p₁).obj M
  have hA' : AbelianSchemePropertyBundle k' π := hA.baseChange_of_field g
  have : IsProper π := hA'.proper
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace π
  have hM' : Scheme.Modules.IsInvertible M' := hM.pullback p₁

  let 𝒰 := X.affineCover.finiteSubcover
  let e := Fintype.equivFin 𝒰.I₀
  let K : X.OrderedAffineCover :=
    { ι := Fin (Fintype.card 𝒰.I₀)
      U := fun i => (𝒰.f (e.symm i)).opensRange
      isAffineOpen := fun i => isAffineOpen_opensRange _
      iSup_eq_top := by
        rw [← 𝒰.iSup_opensRange]
        exact e.symm.surjective.iSup_comp (fun j => (𝒰.f j).opensRange) }

  let F := OModulePresheaf.ofModules π M'
  have hfin : F.CechFinite K :=
    OModulePresheaf.cechFinite_ofModules_of_locallyTrivial π M' hM'.exists_trivialization K
  have hH0 : Module.Finite k' (F.H0 K) := hfin.1

  let instK : ∀ U : X.Opens, Module k' Γ(M', U) := fun U => Scheme.TwoAffineOpenCover.moduleSectionsOfHom π M' U
  let ρ : Γ(M', ⊤) →ₗ[k'] F.cochain K 0 :=
    LinearMap.pi fun s => Scheme.TwoAffineOpenCover.restrictSections π M' (le_top : K.inter s ≤ ⊤)
  have hρ : ∀ m, ρ m ∈ F.H0 K := by
    intro m
    rw [LinearMap.mem_ker]
    funext s
    rw [OModulePresheaf.d_apply]
    show ∑ j : Fin 2, ((-1 : ℤ) ^ (j : ℕ)) • F.res (K.inter_le_inter_face s j) (F.res le_top m) = 0
    simp only [OModulePresheaf.res_res, Fin.sum_univ_two, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one,
      neg_smul, add_neg_cancel]
  let φ : Γ(M', ⊤) →ₗ[k'] F.H0 K := LinearMap.codRestrict (F.H0 K) ρ hρ
  have hφ : Function.Injective φ := by
    intro m₁ m₂ h
    have h' : ∀ s : K.Idx 0, M'.presheaf.map (homOfLE (le_top : K.inter s ≤ ⊤)).op m₁ =
        M'.presheaf.map (homOfLE (le_top : K.inter s ≤ ⊤)).op m₂ := by
      intro s
      have := congrArg (fun c : F.H0 K => (c : F.cochain K 0) s) h
      exact this

    have hcov : (⊤ : X.Opens) ≤ ⨆ s : K.Idx 0, K.inter s := by
      rw [← K.iSup_eq_top]
      refine iSup_le fun i => ?_
      refine le_trans ?_ (le_iSup (fun s : K.Idx 0 => K.inter s) ⟨fun _ => i, fun a b hab => absurd hab (by omega)⟩)
      exact le_iInf fun _ => le_rfl
    exact TopCat.Sheaf.eq_of_locally_eq' (⟨M'.presheaf, M'.isSheaf⟩ : TopCat.Sheaf Ab X.carrier)
      (fun s : K.Idx 0 => K.inter s) ⊤ (fun s => homOfLE le_top) hcov m₁ m₂ h'
  exact Module.Finite.of_injective φ hφ
end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_finite_sections_pullback_fst_of_abelianSchemePropertyBundle
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.finite_sections_pullback_fst_of_abelianSchemePropertyBundle
    (k : Type) [Field k] {A : Scheme} (f : A ⟶ Spec (CommRingCat.of k)) (hA : AbelianSchemePropertyBundle k f)
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M) (k' : Type) [Field k'] (sk : k →+* k') :
    letI : Algebra k' Γ(Limits.pullback f (Spec.map (CommRingCat.ofHom sk)), ⊤) :=
      ((Scheme.ΓSpecIso (.of k')).inv ≫
        (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom sk))).appLE ⊤ ⊤ le_top).hom.toAlgebra
    letI : Module k' Γ((Scheme.Modules.pullback (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom sk)))).obj M, ⊤) :=
      Module.compHom _ (algebraMap k' Γ(Limits.pullback f (Spec.map (CommRingCat.ofHom sk)), ⊤))
    Module.Finite k' Γ((Scheme.Modules.pullback (Limits.pullback.fst f (Spec.map (CommRingCat.ofHom sk)))).obj M, ⊤) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_finite_sections_pullback_fst_of_abelianSchemePropertyBundle.solution
end
