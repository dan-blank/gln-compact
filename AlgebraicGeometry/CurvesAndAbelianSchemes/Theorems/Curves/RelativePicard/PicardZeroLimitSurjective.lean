import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.HomologicalAlgebra.TwoChartCech.KernelRankFieldExtension
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheafOfModules.OverTotalPresheaf
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RelativePicard.EulerAlgebraicEquivalenceCriterion
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RelativePicard.FibreCechRankResidueField
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.NoetherianApproximation.SpecLimitFinitelyGenerated
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RelativePicard.FibreCohomologyPullback
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RelativePicard.PicardPresheafLimitSurjective
namespace FermatProofs.S_AlgebraicGeometry_RelPicard_exists_twoAffineOpenCover_fibre_finrank_H0_eq_and_finrank_H1_eq


universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_RelPicard_exists_twoAffineOpenCover_fibre_finrank_H0_eq_and_finrank_H1_eq.AlgebraicGeometry AlgebraicGeometry.RelPicard FermatProofs.S_AlgebraicGeometry_RelPicard_exists_twoAffineOpenCover_fibre_finrank_H0_eq_and_finrank_H1_eq.AlgebraicGeometry.RelPicard NeronModelInfra"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Surjective Scheme.Modules.pullback Spec Scheme Scheme.Modules.pullbackCongr Scheme.Modules Scheme.Modules.pullbackComp Scheme.Modules.IsInvertible Scheme.TwoAffineOpenCover Scheme.TwoAffineOpenCover.specMap Scheme.TwoAffineOpenCover.exists_sectionsOf_baseChange_equiv_of_locallyTrivial Scheme.TwoAffineOpenCover.exists_linearEquiv_sectionsOf_of_iso"
namespace RelPicard
p2m_export "AlgebraicGeometry.RelPicard" "fibreAt fibreModule"
namespace ChiExt
p2m_open "AlgebraicGeometry.RelPicard AlgebraicGeometry"

open TensorProduct

theorem main
    {k : Type u} [Field k] {k' : Type u} [Field k'] [Algebra k k']
    {P0 P1 P01 : Type u} [AddCommGroup P0] [Module k P0] [AddCommGroup P1] [Module k P1] [AddCommGroup P01] [Module k P01]
    (r0 : P0 →ₗ[k] P01) (r1 : P1 →ₗ[k] P01)
    {Q0 Q1 Q01 : Type u} [AddCommGroup Q0] [Module k' Q0] [AddCommGroup Q1] [Module k' Q1] [AddCommGroup Q01] [Module k' Q01]
    (s0 : Q0 →ₗ[k'] Q01) (s1 : Q1 →ₗ[k'] Q01)
    (e0 : k' ⊗[k] P0 ≃ₗ[k'] Q0) (e1 : k' ⊗[k] P1 ≃ₗ[k'] Q1) (e01 : k' ⊗[k] P01 ≃ₗ[k'] Q01)
    (h0 : ∀ x, e01 ((r0.baseChange k') x) = s0 (e0 x)) (h1 : ∀ x, e01 ((r1.baseChange k') x) = s1 (e1 x)) :
    Module.finrank k' (LinearMap.ker ((-s0).coprod s1)) = Module.finrank k (LinearMap.ker ((-r0).coprod r1)) ∧
      Module.finrank k' (Q01 ⧸ LinearMap.range ((-s0).coprod s1)) =
        Module.finrank k (P01 ⧸ LinearMap.range ((-r0).coprod r1)) := by
  classical
  set d : P0 × P1 →ₗ[k] P01 := (-r0).coprod r1 with hd
  set d' : Q0 × Q1 →ₗ[k'] Q01 := (-s0).coprod s1 with hd'

  let E : k' ⊗[k] (P0 × P1) ≃ₗ[k'] Q0 × Q1 := TensorProduct.prodRight k k' k' P0 P1 ≪≫ₗ e0.prodCongr e1

  have hsq : ∀ z, e01 ((d.baseChange k') z) = d' (E z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a p =>
      obtain ⟨p0, p1⟩ := p
      have hr0 : e01 (a ⊗ₜ[k] r0 p0) = s0 (e0 (a ⊗ₜ[k] p0)) := by
        have := h0 (a ⊗ₜ[k] p0); rwa [LinearMap.baseChange_tmul] at this
      have hr1 : e01 (a ⊗ₜ[k] r1 p1) = s1 (e1 (a ⊗ₜ[k] p1)) := by
        have := h1 (a ⊗ₜ[k] p1); rwa [LinearMap.baseChange_tmul] at this
      simp only [E, d, d', LinearMap.baseChange_tmul, LinearMap.coprod_apply, LinearMap.neg_apply, LinearEquiv.trans_apply,
        TensorProduct.prodRight_tmul, LinearEquiv.prodCongr_apply, TensorProduct.tmul_add, TensorProduct.tmul_neg, map_add,
        map_neg, hr0, hr1]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hcomp : (e01 : k' ⊗[k] P01 →ₗ[k'] Q01) ∘ₗ d.baseChange k' = d' ∘ₗ (E : k' ⊗[k] (P0 × P1) →ₗ[k'] Q0 × Q1) :=
    LinearMap.ext hsq

  have hd'eq : d' = ((e01 : k' ⊗[k] P01 →ₗ[k'] Q01) ∘ₗ d.baseChange k') ∘ₗ (E.symm : Q0 × Q1 →ₗ[k'] k' ⊗[k] (P0 × P1)) := by
    rw [hcomp, LinearMap.comp_assoc, LinearEquiv.comp_symm, LinearMap.comp_id]

  have hker : LinearMap.ker d' = (LinearMap.ker (d.baseChange k')).map (E : k' ⊗[k] (P0 × P1) →ₗ[k'] Q0 × Q1) := by
    rw [hd'eq, LinearMap.ker_comp, LinearMap.ker_comp_of_ker_eq_bot _ e01.ker, Submodule.map_equiv_eq_comap_symm]
  have hfin1 : Module.finrank k' (LinearMap.ker d') = Module.finrank k' (LinearMap.ker (d.baseChange k')) := by
    rw [hker, LinearEquiv.finrank_map_eq]
  have hfin2 : Module.finrank k (LinearMap.ker (d.baseChange k)) = Module.finrank k' (LinearMap.ker (d.baseChange k')) :=
    TwoChartCech.finrank_ker_baseChange_eq_of_field_extension d k k'
  have hlid : LinearMap.ker (d.baseChange k) =
      (LinearMap.ker d).map ((TensorProduct.lid k (P0 × P1)).symm : P0 × P1 →ₗ[k] k ⊗[k] (P0 × P1)) := by
    have hcomp' : d.baseChange k = ((TensorProduct.lid k P01).symm : P01 →ₗ[k] k ⊗[k] P01) ∘ₗ d ∘ₗ
        (TensorProduct.lid k (P0 × P1) : k ⊗[k] (P0 × P1) →ₗ[k] P0 × P1) := by
      apply TensorProduct.ext'
      intro a p
      simp [LinearMap.baseChange_tmul, TensorProduct.lid_tmul, map_smul, TensorProduct.smul_tmul', smul_eq_mul]
    rw [hcomp', LinearMap.ker_comp_of_ker_eq_bot _ (TensorProduct.lid k P01).symm.ker, LinearMap.ker_comp,
      Submodule.comap_equiv_eq_map_symm]
  have hfin3 : Module.finrank k (LinearMap.ker (d.baseChange k)) = Module.finrank k (LinearMap.ker d) := by
    rw [hlid, LinearEquiv.finrank_map_eq]
  refine ⟨by rw [hfin1, ← hfin2, hfin3], ?_⟩

  have hrange : (LinearMap.range (d.baseChange k')).map (e01 : k' ⊗[k] P01 →ₗ[k'] Q01) = LinearMap.range d' := by
    rw [hd'eq, LinearMap.range_comp_of_range_eq_top _ E.symm.range, LinearMap.range_comp]
  have q1 : (Q01 ⧸ LinearMap.range d') ≃ₗ[k'] ((k' ⊗[k] P01) ⧸ LinearMap.range (d.baseChange k')) :=
    (Submodule.Quotient.equiv _ _ e01 hrange).symm
  have hex : Function.Exact (d.baseChange k') ((LinearMap.range d).mkQ.baseChange k') := by
    have h := lTensor_exact k' (LinearMap.exact_map_mkQ_range d) (Submodule.mkQ_surjective _)
    intro y
    have hy := h y
    simp only [LinearMap.baseChange_eq_ltensor, Set.mem_range] at hy ⊢
    exact hy
  have hsurj : Function.Surjective ((LinearMap.range d).mkQ.baseChange k') := by
    rw [LinearMap.baseChange_eq_ltensor]
    exact LinearMap.lTensor_surjective k' (Submodule.mkQ_surjective _)
  have q2 : ((k' ⊗[k] P01) ⧸ LinearMap.range (d.baseChange k')) ≃ₗ[k'] k' ⊗[k] (P01 ⧸ LinearMap.range d) :=
    hex.linearEquivOfSurjective hsurj
  rw [(q1 ≪≫ₗ q2).finrank_eq, Module.finrank_baseChange]

theorem finrank_H0_eq_and_finrank_H1_eq_baseChange
    {k : Type u} [Field k] {X : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of k)) (𝒱 : X.TwoAffineOpenCover)
    (M : X.Modules)
    (hM : ∀ p : X, ∃ U : X.Opens, p ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
    (k' : Type u) [Field k'] [Algebra k k'] :
    Module.finrank k'
        ((𝒱.pullback x k').sectionsOf (pullback.snd x (Scheme.TwoAffineOpenCover.specMap k k'))
          ((Scheme.Modules.pullback (pullback.fst x (Scheme.TwoAffineOpenCover.specMap k k'))).obj M)).H0 =
      Module.finrank k (𝒱.sectionsOf x M).H0 ∧
    Module.finrank k'
        ((𝒱.pullback x k').sectionsOf (pullback.snd x (Scheme.TwoAffineOpenCover.specMap k k'))
          ((Scheme.Modules.pullback (pullback.fst x (Scheme.TwoAffineOpenCover.specMap k k'))).obj M)).H1 =
      Module.finrank k (𝒱.sectionsOf x M).H1 := by
  obtain ⟨e0, e1, e01, h0, h1, -, -, -⟩ :=
    Scheme.TwoAffineOpenCover.exists_sectionsOf_baseChange_equiv_of_locallyTrivial 𝒱 x M hM k'
  exact main _ _ _ _ e0 e1 e01 h0 h1

theorem twoAffineOpenCover_ext {X : Scheme.{u}} {𝒱 𝒱' : X.TwoAffineOpenCover} (h0 : 𝒱.U0 = 𝒱'.U0)
    (h1 : 𝒱.U1 = 𝒱'.U1) : 𝒱 = 𝒱' := by
  obtain ⟨U0, U1, _, _, _, _⟩ := 𝒱
  obtain ⟨U0', U1', _, _, _, _⟩ := 𝒱'
  cases h0
  cases h1
  rfl

end AlgebraicGeometry.RelPicard.ChiExt

open AlgebraicGeometry.RelPicard.ChiExt

theorem solution
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    {k : Type u} [Field k] (s : Spec (CommRingCat.of k) ⟶ T)
    (𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover) (K : Type u) [Field K] [Algebra k K] :
    ∃ 𝒲' : (pullback (pullback.snd c t) (Scheme.TwoAffineOpenCover.specMap k K ≫ s)).TwoAffineOpenCover,
      ∀ (F : (pullback c t).Modules), Scheme.Modules.IsInvertible F →
        Module.finrank K (𝒲'.sectionsOf (fibreAt c t (Scheme.TwoAffineOpenCover.specMap k K ≫ s))
            (fibreModule c t (Scheme.TwoAffineOpenCover.specMap k K ≫ s) F)).H0 =
          Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s F)).H0 ∧
        Module.finrank K (𝒲'.sectionsOf (fibreAt c t (Scheme.TwoAffineOpenCover.specMap k K ≫ s))
            (fibreModule c t (Scheme.TwoAffineOpenCover.specMap k K ≫ s) F)).H1 =
          Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s F)).H1 := by

  let ψ : pullback (pullback.snd (pullback.snd c t) s) (Scheme.TwoAffineOpenCover.specMap k K) ≅
      pullback (pullback.snd c t) (Scheme.TwoAffineOpenCover.specMap k K ≫ s) :=
    pullbackLeftPullbackSndIso (pullback.snd c t) s (Scheme.TwoAffineOpenCover.specMap k K)
  let φ : pullback (pullback.snd c t) (Scheme.TwoAffineOpenCover.specMap k K ≫ s) ≅
      pullback (fibreAt c t s) (Scheme.TwoAffineOpenCover.specMap k K) := ψ.symm
  have hφx : φ.hom ≫ pullback.snd (fibreAt c t s) (Scheme.TwoAffineOpenCover.specMap k K) =
      fibreAt c t (Scheme.TwoAffineOpenCover.specMap k K ≫ s) := by
    change ψ.inv ≫ pullback.snd (pullback.snd (pullback.snd c t) s) (Scheme.TwoAffineOpenCover.specMap k K) =
      pullback.snd (pullback.snd c t) (Scheme.TwoAffineOpenCover.specMap k K ≫ s)
    rw [Iso.inv_comp_eq]
    exact (pullbackLeftPullbackSndIso_hom_snd _ _ _).symm
  have hφfst : φ.hom ≫ pullback.fst (fibreAt c t s) (Scheme.TwoAffineOpenCover.specMap k K) ≫ pullback.fst (pullback.snd c t) s =
      pullback.fst (pullback.snd c t) (Scheme.TwoAffineOpenCover.specMap k K ≫ s) := by
    change ψ.inv ≫ pullback.fst (pullback.snd (pullback.snd c t) s) (Scheme.TwoAffineOpenCover.specMap k K) ≫
        pullback.fst (pullback.snd c t) s =
      pullback.fst (pullback.snd c t) (Scheme.TwoAffineOpenCover.specMap k K ≫ s)
    rw [Iso.inv_comp_eq]
    exact (pullbackLeftPullbackSndIso_hom_fst _ _ _).symm

  obtain ⟨𝒲', hW0, hW1, -, -⟩ := Scheme.TwoAffineOpenCover.exists_linearEquiv_sectionsOf_of_iso
    (fibreAt c t (Scheme.TwoAffineOpenCover.specMap k K ≫ s))
    (pullback.snd (fibreAt c t s) (Scheme.TwoAffineOpenCover.specMap k K)) φ hφx
    (𝒲.pullback (fibreAt c t s) K)
    (SheafOfModules.unit (pullback (fibreAt c t s) (Scheme.TwoAffineOpenCover.specMap k K)).ringCatSheaf)
    ((Scheme.Modules.pullback φ.hom).obj
      (SheafOfModules.unit (pullback (fibreAt c t s) (Scheme.TwoAffineOpenCover.specMap k K)).ringCatSheaf))
    (Iso.refl _)
  refine ⟨𝒲', fun F hF => ?_⟩

  have hM : Scheme.Modules.IsInvertible (fibreModule c t s F) := hF.pullback _
  obtain ⟨h0, h1⟩ := finrank_H0_eq_and_finrank_H1_eq_baseChange (fibreAt c t s) 𝒲 (fibreModule c t s F) hM.1 K

  let e : fibreModule c t (Scheme.TwoAffineOpenCover.specMap k K ≫ s) F ≅ (Scheme.Modules.pullback φ.hom).obj
      ((Scheme.Modules.pullback (pullback.fst (fibreAt c t s) (Scheme.TwoAffineOpenCover.specMap k K))).obj
        (fibreModule c t s F)) :=
    ((Scheme.Modules.pullbackCongr hφfst).app F).symm ≪≫
      ((Scheme.Modules.pullbackComp (φ.hom ≫ pullback.fst (fibreAt c t s) (Scheme.TwoAffineOpenCover.specMap k K))
        (pullback.fst (pullback.snd c t) s)).app F).symm ≪≫
      ((Scheme.Modules.pullbackComp φ.hom (pullback.fst (fibreAt c t s) (Scheme.TwoAffineOpenCover.specMap k K))).app _).symm
  obtain ⟨𝒱, hV0, hV1, ⟨f0⟩, ⟨f1⟩⟩ := Scheme.TwoAffineOpenCover.exists_linearEquiv_sectionsOf_of_iso
    (fibreAt c t (Scheme.TwoAffineOpenCover.specMap k K ≫ s))
    (pullback.snd (fibreAt c t s) (Scheme.TwoAffineOpenCover.specMap k K)) φ hφx
    (𝒲.pullback (fibreAt c t s) K) _ _ e
  obtain rfl : 𝒱 = 𝒲' := twoAffineOpenCover_ext (hV0.trans hW0.symm) (hV1.trans hW1.symm)
  exact ⟨f0.finrank_eq.trans h0, f1.finrank_eq.trans h1⟩
end S_AlgebraicGeometry_RelPicard_exists_twoAffineOpenCover_fibre_finrank_H0_eq_and_finrank_H1_eq
end FermatProofs
section


universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra

theorem AlgebraicGeometry.RelPicard.exists_twoAffineOpenCover_fibre_finrank_H0_eq_and_finrank_H1_eq
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    {k : Type u} [Field k] (s : Spec (CommRingCat.of k) ⟶ T)
    (𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover) (K : Type u) [Field K] [Algebra k K] :
    ∃ 𝒲' : (pullback (pullback.snd c t) (Scheme.TwoAffineOpenCover.specMap k K ≫ s)).TwoAffineOpenCover,
      ∀ (F : (pullback c t).Modules), Scheme.Modules.IsInvertible F →
        Module.finrank K (𝒲'.sectionsOf (fibreAt c t (Scheme.TwoAffineOpenCover.specMap k K ≫ s))
            (fibreModule c t (Scheme.TwoAffineOpenCover.specMap k K ≫ s) F)).H0 =
          Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s F)).H0 ∧
        Module.finrank K (𝒲'.sectionsOf (fibreAt c t (Scheme.TwoAffineOpenCover.specMap k K ≫ s))
            (fibreModule c t (Scheme.TwoAffineOpenCover.specMap k K ≫ s) F)).H1 =
          Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s F)).H1 := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_RelPicard_exists_twoAffineOpenCover_fibre_finrank_H0_eq_and_finrank_H1_eq.solution
end
namespace FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_isLocallyConstant_finrank_ker_sub_finrank_coker_cechDiff_baseChange


universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

namespace ChiLocallyConstant

theorem flat_prod {R : Type*} [CommRing R] (M N : Type*) [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [Module.Flat R M] [Module.Flat R N] : Module.Flat R (M × N) := by
  rw [Module.Flat.iff_lTensor_injective']
  intro I
  have hM := (Module.Flat.iff_lTensor_injective'.mp (inferInstance : Module.Flat R M)) I
  have hN := (Module.Flat.iff_lTensor_injective'.mp (inferInstance : Module.Flat R N)) I
  have key' : ∀ (p : M × N) (i : I), TensorProduct.prodLeft R R M N R (LinearMap.lTensor (M × N) I.subtype (p ⊗ₜ i)) =
      ((LinearMap.lTensor M I.subtype).prodMap (LinearMap.lTensor N I.subtype)) (TensorProduct.prodLeft R R M N I (p ⊗ₜ i)) := by
    intro p i
    obtain ⟨m, n⟩ := p
    simp [TensorProduct.prodLeft_tmul, LinearMap.lTensor_tmul]
  have key : ∀ x, TensorProduct.prodLeft R R M N R (LinearMap.lTensor (M × N) I.subtype x) =
      ((LinearMap.lTensor M I.subtype).prodMap (LinearMap.lTensor N I.subtype)) (TensorProduct.prodLeft R R M N I x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul p i => exact key' p i
  intro x y hxy
  apply (TensorProduct.prodLeft R R M N I).injective
  have hxy' := congrArg (TensorProduct.prodLeft R R M N R) hxy
  rw [key, key] at hxy'
  have h1 := congrArg Prod.fst hxy'
  have h2 := congrArg Prod.snd hxy'
  simp only [LinearMap.prodMap_apply] at h1 h2
  exact Prod.ext (hM h1) (hN h2)

end ChiLocallyConstant

theorem solution
    {A : Type u} [CommRing A] [IsNoetherianRing A] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of A))
    [IsProper c] [Flat c] (𝒱 : C.TwoAffineOpenCover) (M : C.Modules) (hM : Scheme.Modules.IsInvertible M) :
    IsLocallyConstant fun 𝔭 : PrimeSpectrum A =>
      (Module.finrank 𝔭.asIdeal.ResidueField
          (LinearMap.ker ((𝒱.sectionsOf c M).cechDiff.baseChange 𝔭.asIdeal.ResidueField)) : ℤ) -
        Module.finrank 𝔭.asIdeal.ResidueField
          ((𝔭.asIdeal.ResidueField ⊗[A] (𝒱.sectionsOf c M).M01) ⧸
            LinearMap.range ((𝒱.sectionsOf c M).cechDiff.baseChange 𝔭.asIdeal.ResidueField)) := by

  have flatOf : ∀ (U : C.Opens) (hU : IsAffineOpen U),
      letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom c M U
      Module.Flat A Γ(M, U) := by
    intro U hU
    let := Scheme.TwoAffineOpenCover.algebraOfHom c U
    let := Scheme.TwoAffineOpenCover.moduleSectionsOfHom c M U
    have := Scheme.TwoAffineOpenCover.isScalarTower_sections c M U
    have : Module.Flat A Γ(C, U) := Scheme.TwoAffineOpenCover.flat_sections_of_flat c U hU
    have : Module.Projective Γ(C, U) Γ(M, U) :=
      Scheme.Modules.projective_sections_of_locallyTrivial _ hM.1 ⟨U, hU⟩
    exact Module.Flat.trans A Γ(C, U) Γ(M, U)
  have : Module.Flat A (𝒱.sectionsOf c M).M0 := flatOf _ 𝒱.isAffineOpen_U0
  have : Module.Flat A (𝒱.sectionsOf c M).M1 := flatOf _ 𝒱.isAffineOpen_U1
  have : Module.Flat A (𝒱.sectionsOf c M).M01 := flatOf _ 𝒱.isAffineOpen_inf
  have : Module.Flat A ((𝒱.sectionsOf c M).M0 × (𝒱.sectionsOf c M).M1) := ChiLocallyConstant.flat_prod _ _

  have hcf := OModulePresheaf.cechFinite_ofModules_of_locallyTrivial c M hM.1 𝒱.toOrderedAffineCover
  obtain ⟨hfin0, hfin1⟩ := (OModulePresheaf.cechFinite_toOrderedAffineCover_iff _ _).mp hcf
  have : Module.Finite A (LinearMap.ker (𝒱.sectionsOf c M).cechDiff) := hfin0
  have : Module.Finite A ((𝒱.sectionsOf c M).M01 ⧸ LinearMap.range (𝒱.sectionsOf c M).cechDiff) := hfin1
  exact TwoChartCech.isLocallyConstant_fibreEulerChar (𝒱.sectionsOf c M).cechDiff
end S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_isLocallyConstant_finrank_ker_sub_finrank_coker_cechDiff_baseChange
end FermatProofs
section


universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
theorem AlgebraicGeometry.Scheme.TwoAffineOpenCover.isLocallyConstant_finrank_ker_sub_finrank_coker_cechDiff_baseChange
    {A : Type u} [CommRing A] [IsNoetherianRing A] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of A))
    [IsProper c] [Flat c] (𝒱 : C.TwoAffineOpenCover) (M : C.Modules) (hM : Scheme.Modules.IsInvertible M) :
    IsLocallyConstant fun 𝔭 : PrimeSpectrum A =>
      (Module.finrank 𝔭.asIdeal.ResidueField
          (LinearMap.ker ((𝒱.sectionsOf c M).cechDiff.baseChange 𝔭.asIdeal.ResidueField)) : ℤ) -
        Module.finrank 𝔭.asIdeal.ResidueField
          ((𝔭.asIdeal.ResidueField ⊗[A] (𝒱.sectionsOf c M).M01) ⧸
            LinearMap.range ((𝒱.sectionsOf c M).cechDiff.baseChange 𝔭.asIdeal.ResidueField)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_TwoAffineOpenCover_isLocallyConstant_finrank_ker_sub_finrank_coker_cechDiff_baseChange.solution
end
namespace FermatProofs.S_AlgebraicGeometry_RelPicard_isOpen_setOf_isAlgEquivZero_fibre

set_option maxHeartbeats 800000

universe u

p2m_open "CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra TensorProduct"

noncomputable section

namespace Pic0Locus

theorem cover_ext {X : Scheme.{u}} {𝒱 𝒱' : X.TwoAffineOpenCover}
    (h0 : 𝒱.U0 = 𝒱'.U0) (h1 : 𝒱.U1 = 𝒱'.U1) : 𝒱 = 𝒱' := by
  cases 𝒱; cases 𝒱'; cases h0; cases h1; rfl

theorem finrank_H0_H1_congr {k : Type u} [Field k] {X : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of k))
    (𝒱 : X.TwoAffineOpenCover) {M M' : X.Modules} (e : M ≅ M') :
    Module.finrank k (𝒱.sectionsOf x M).H0 = Module.finrank k (𝒱.sectionsOf x M').H0 ∧
      Module.finrank k (𝒱.sectionsOf x M).H1 = Module.finrank k (𝒱.sectionsOf x M').H1 := by
  obtain ⟨𝒱₂, h0, h1, ⟨e0⟩, ⟨e1⟩⟩ :=
    Scheme.TwoAffineOpenCover.exists_linearEquiv_sectionsOf_of_iso x x (Iso.refl X) (Category.id_comp x)
      𝒱 M' M (e ≪≫ ((Scheme.Modules.pullbackId X).app M').symm)
  obtain rfl : 𝒱₂ = 𝒱 := cover_ext h0 h1
  exact ⟨e0.finrank_eq, e1.finrank_eq⟩

theorem specMap_residueField_base {A : Type u} [CommRing A] (𝔭 : PrimeSpectrum A) (p : Spec (CommRingCat.of 𝔭.asIdeal.ResidueField)) :
    (Scheme.TwoAffineOpenCover.specMap A 𝔭.asIdeal.ResidueField).base p = 𝔭 := by
  apply PrimeSpectrum.ext
  have hp : p.asIdeal = ⊥ := (Ideal.eq_bot_or_top _).resolve_right p.isPrime.ne_top
  change Ideal.comap (algebraMap A 𝔭.asIdeal.ResidueField) p.asIdeal = 𝔭.asIdeal
  rw [hp, ← RingHom.ker_eq_comap_bot, Ideal.ker_algebraMap_residueField]

end Pic0Locus

open Pic0Locus in
set_option maxHeartbeats 6400000 in
set_option synthInstance.maxHeartbeats 800000 in

theorem Pic0Locus.main
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t] (L : RigidifiedLineBundle c ε t) :
    IsOpen {x : T | ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ T),
      Set.range ⇑s ⊆ {x} → IsAlgEquivZero (fibreAt c t s) (fibreModule c t s L.L)} := by
  classical
  obtain ⟨𝔉, -⟩ := h𝔉 0
  have : Smooth c := SmoothOfRelativeDimension.smooth (n := 1) (f := c)
  have := smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian t

  have fibre_inst : ∀ {k : Type u} [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ T),
      IsIntegral (pullback (pullback.snd c t) s) ∧ IsProper (fibreAt c t s) ∧
        SmoothOfRelativeDimension 1 (fibreAt c t s) := by
    intro k _ _ s
    have : SmoothOfRelativeDimension 1 (pullback.snd c t) :=
      MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1) _ _ inferInstance
    have : IsProper (pullback.snd c t) := MorphismProperty.pullback_snd (P := @IsProper) _ _ inferInstance
    refine ⟨?_, ?_, ?_⟩
    · exact GeometricallyIntegral.geometrically_isIntegral (f := pullback.snd c t) s
        (pullback.fst (pullback.snd c t) s) (pullback.snd (pullback.snd c t) s) (IsPullback.of_hasPullback _ _)
    · exact MorphismProperty.pullback_snd (P := @IsProper) _ _ inferInstance
    · exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1) _ _ inferInstance

  have chi_unit : ∀ {k : Type u} [Field k] (s : Spec (CommRingCat.of k) ⟶ T)
      (𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover),
      Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s (𝟙_ (pullback c t).Modules))).H0 =
        Module.finrank k (𝒲.sectionsOf (fibreAt c t s)
          (SheafOfModules.unit (pullback (pullback.snd c t) s).ringCatSheaf : (pullback (pullback.snd c t) s).Modules)).H0 ∧
      Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s (𝟙_ (pullback c t).Modules))).H1 =
        Module.finrank k (𝒲.sectionsOf (fibreAt c t s)
          (SheafOfModules.unit (pullback (pullback.snd c t) s).ringCatSheaf : (pullback (pullback.snd c t) s).Modules)).H1 :=
    fun s 𝒲 => finrank_H0_H1_congr (fibreAt c t s) 𝒲
      (Scheme.Modules.pullbackTensorUnitObjIso (pullback.fst (pullback.snd c t) s))
  rw [isOpen_iff_forall_mem_open]
  intro x hx

  obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := (⊤ : T.Opens)) trivial
  have : IsNoetherianRing Γ(T, W) := IsLocallyNoetherian.component_noetherian ⟨W, hW⟩
  let : Algebra R Γ(T, W) := Scheme.TwoAffineOpenCover.algebraOfHom t W
  set A : Type u := Γ(T, W) with hA
  set j : Spec (CommRingCat.of A) ⟶ T := hW.fromSpec with hjdef
  have hj : j ≫ t = Scheme.TwoAffineOpenCover.specMap R A := by
    have e1 : CommRingCat.ofHom (algebraMap R A) = (Scheme.ΓSpecIso (.of R)).inv ≫ t.appLE ⊤ W le_top := rfl
    rw [hjdef, Scheme.TwoAffineOpenCover.specMap, e1, Spec.map_comp, ← Scheme.isoSpec_Spec_inv,
      ← IsAffineOpen.fromSpec_top, IsAffineOpen.SpecMap_appLE_fromSpec t (isAffineOpen_top _) hW]

  set CA := pullback c (Scheme.TwoAffineOpenCover.specMap R A) with hCA
  set πA : CA ⟶ Spec (CommRingCat.of A) := pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A) with hπA
  set g' : CA ⟶ pullback c t := pullback.map c (Scheme.TwoAffineOpenCover.specMap R A) c t (𝟙 C) j (𝟙 _)
    (by simp) (by rw [Category.comp_id, hj]) with hg'
  have hg'fst : g' ≫ pullback.fst c t = pullback.fst c (Scheme.TwoAffineOpenCover.specMap R A) := by
    rw [hg', pullback.lift_fst, Category.comp_id]
  have hg'snd : g' ≫ pullback.snd c t = πA ≫ j := by
    rw [hg', pullback.lift_snd]
  have hcart : IsPullback g' πA (pullback.snd c t) j := by
    refine IsPullback.of_right ?_ hg'snd (IsPullback.of_hasPullback c t)
    rw [hg'fst, hj]
    exact IsPullback.of_hasPullback c (Scheme.TwoAffineOpenCover.specMap R A)
  have : IsProper πA := MorphismProperty.pullback_snd (P := @IsProper) _ _ inferInstance
  have : Flat πA := MorphismProperty.pullback_snd (P := @Flat) _ _ inferInstance
  let 𝒱 : CA.TwoAffineOpenCover := 𝔉.twoAffineOpenCover.pullback c A

  let d : (pullback c t).Modules → PrimeSpectrum A → ℤ := fun M 𝔭 =>
    (Module.finrank 𝔭.asIdeal.ResidueField
        (LinearMap.ker ((𝒱.sectionsOf πA ((Scheme.Modules.pullback g').obj M)).cechDiff.baseChange
          𝔭.asIdeal.ResidueField)) : ℤ) -
      Module.finrank 𝔭.asIdeal.ResidueField
        ((𝔭.asIdeal.ResidueField ⊗[A] (𝒱.sectionsOf πA ((Scheme.Modules.pullback g').obj M)).M01) ⧸
          LinearMap.range ((𝒱.sectionsOf πA ((Scheme.Modules.pullback g').obj M)).cechDiff.baseChange
            𝔭.asIdeal.ResidueField))
  have hdL : IsLocallyConstant (d L.L) :=
    Scheme.TwoAffineOpenCover.isLocallyConstant_finrank_ker_sub_finrank_coker_cechDiff_baseChange πA 𝒱 _
      (L.isInvertible.pullback g')
  have hdO : IsLocallyConstant (d (𝟙_ (pullback c t).Modules)) :=
    Scheme.TwoAffineOpenCover.isLocallyConstant_finrank_ker_sub_finrank_coker_cechDiff_baseChange πA 𝒱 _
      ((Scheme.Modules.isInvertible_unit _).pullback g')
  have hVopen : IsOpen {𝔭 : PrimeSpectrum A | d L.L 𝔭 = d (𝟙_ (pullback c t).Modules) 𝔭} := by
    have := (hdL.comp₂ hdO (· - ·)).isOpen_fiber 0
    simp only [sub_eq_zero] at this
    exact this

  have key_imp : ∀ (𝔭 : PrimeSpectrum A) (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ T),
      s.base (IsLocalRing.closedPoint k) = j.base 𝔭 →
        (IsAlgEquivZero (fibreAt c t s) (fibreModule c t s L.L) ↔ d L.L 𝔭 = d (𝟙_ (pullback c t).Modules) 𝔭) := by
    intro 𝔭 k _ _ s hs
    obtain ⟨hint, hprop, hsm⟩ := fibre_inst s
    have := hint; have := hprop; have := hsm
    obtain ⟨𝒲, h𝒲⟩ :=
      exists_twoAffineOpenCover_fibre_finrank_eq_finrank_cechDiff_baseChange_residueField c t j πA g' hcart 𝒱 𝔭 s hs
    obtain ⟨hL0, hL1⟩ := h𝒲 L.L L.isInvertible
    obtain ⟨hO0, hO1⟩ := h𝒲 (𝟙_ _) (Scheme.Modules.isInvertible_unit _)
    obtain ⟨hu0, hu1⟩ := chi_unit s 𝒲
    rw [isAlgEquivZero_iff_eulerChar_sectionsOf_eq k (fibreAt c t s) (fibreModule c t s L.L)
      (L.isInvertible.pullback _) 𝒲]
    simp only [d]
    rw [← hu0, ← hu1, hL0, hL1, hO0, hO1]
  refine ⟨j.base '' {𝔭 : PrimeSpectrum A | d L.L 𝔭 = d (𝟙_ (pullback c t).Modules) 𝔭}, ?_,
    j.isOpenEmbedding.isOpenMap _ hVopen, ?_⟩
  ·
    rintro _ ⟨𝔭, h𝔭, rfl⟩ k _ _ s hs
    have hs' : s.base (IsLocalRing.closedPoint k) = j.base 𝔭 := hs ⟨_, rfl⟩
    exact (key_imp 𝔭 k s hs').mpr h𝔭
  ·
    have hxr : x ∈ Set.range ⇑j.base := by
      rw [hjdef]
      change x ∈ Set.range hW.fromSpec
      rw [hW.range_fromSpec]; exact hxW
    obtain ⟨𝔭, rfl⟩ := hxr
    refine ⟨𝔭, ?_, rfl⟩

    let K : Type u := AlgebraicClosure 𝔭.asIdeal.ResidueField
    let sb : Spec (CommRingCat.of K) ⟶ T :=
      Scheme.TwoAffineOpenCover.specMap 𝔭.asIdeal.ResidueField K ≫
        Scheme.TwoAffineOpenCover.specMap A 𝔭.asIdeal.ResidueField ≫ j
    have hsb : sb.base (IsLocalRing.closedPoint K) = j.base 𝔭 := by
      change j.base ((Scheme.TwoAffineOpenCover.specMap A 𝔭.asIdeal.ResidueField).base
        ((Scheme.TwoAffineOpenCover.specMap 𝔭.asIdeal.ResidueField K).base (IsLocalRing.closedPoint K))) = j.base 𝔭
      rw [specMap_residueField_base]
    have hrange : Set.range ⇑sb ⊆ {j.base 𝔭} := by
      rintro _ ⟨y, rfl⟩
      rw [Subsingleton.elim y (IsLocalRing.closedPoint K)]
      exact hsb
    exact (key_imp 𝔭 K sb hsb).mp (hx K sb hrange)

end

open Pic0Locus in
theorem solution
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t] (L : RigidifiedLineBundle c ε t) :
    IsOpen {x : T | ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ T),
      Set.range ⇑s ⊆ {x} → IsAlgEquivZero (fibreAt c t s) (fibreModule c t s L.L)}:=
  Pic0Locus.main R c ε h𝔉 t L
end S_AlgebraicGeometry_RelPicard_isOpen_setOf_isAlgEquivZero_fibre
end FermatProofs
section


universe u

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory AlgebraicGeometry AlgebraicGeometry.RelPicard
  NeronModelInfra

theorem AlgebraicGeometry.RelPicard.isOpen_setOf_isAlgEquivZero_fibre
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t] (L : RigidifiedLineBundle c ε t) :
    IsOpen {x : T | ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ T),
      Set.range ⇑s ⊆ {x} → IsAlgEquivZero (fibreAt c t s) (fibreModule c t s L.L)} := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_RelPicard_isOpen_setOf_isAlgEquivZero_fibre.solution
end
namespace FermatProofs.PicardZeroLimitSurjectivity


universe u

p2m_open "CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FermatProofs.PicardZeroLimitSurjectivity.AlgebraicGeometry AlgebraicGeometry.RelPicard FermatProofs.PicardZeroLimitSurjectivity.AlgebraicGeometry.RelPicard NeronModelInfra AlgebraicGeometry.AffineLimit"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec.map_comp Spec.map_preimage SmoothOfRelativeDimension IsProper Scheme.Modules.pullback Scheme.Hom GeometricallyIntegral exists_map_eq_top LocallyOfFiniteType GeometricallyIntegral.isIntegral_of_subsingleton Spec IsIntegral Spec.map Scheme smoothOfRelativeDimension_isStableUnderBaseChange Spec.preimage HasRingHomProperty.Spec_iff Scheme.Modules.pullbackCongr Scheme.Modules.pullbackId Scheme.Modules HasRingHomProperty geometrically Scheme.Modules.pullbackComp Scheme.Hom.id_preimage Scheme.Modules.pullbackUnitIso Scheme.Modules.isInvertible_unit SmoothProperCurve.FiniteMapData Scheme.TwoAffineOpenCover Scheme.TwoAffineOpenCover.specMap AffineLimit.IsLocallyFinitePresentationSurj FGSubalgebra FGSubalgebra.specDiagram FGSubalgebra.specCone FGSubalgebra.nonempty_isLimit_specCone Scheme.TwoAffineOpenCover.exists_linearEquiv_sectionsOf_of_iso"
namespace RelPicard
p2m_export "AlgebraicGeometry.RelPicard" "baseChangeSnd RigidifiedLineBundle relPicardPresheaf fibreAt IsAlgEquivZero FibrewiseAlgEquivZero IsAlgEquivZero.of_iso FibrewiseAlgEquivZero.pullback algEquivZeroCut relSubPicPresheaf fibreModule isAlgEquivZero_iff_eulerChar_sectionsOf_eq exists_twoAffineOpenCover_fibre_linearEquiv_sectionsOf_of_isPullback exists_twoAffineOpenCover_fibre_finrank_H0_eq_and_finrank_H1_eq isLocallyFinitePresentationSurj_relPicardPresheaf isOpen_setOf_isAlgEquivZero_fibre"
namespace LfpPicSurj
p2m_open "AlgebraicGeometry.RelPicard AlgebraicGeometry"

variable {R : Type u} [CommRing R]

theorem twoAffineOpenCover_ext {X : Scheme.{u}} {𝒱 𝒲 : X.TwoAffineOpenCover}
    (h0 : 𝒱.U0 = 𝒲.U0) (h1 : 𝒱.U1 = 𝒲.U1) : 𝒱 = 𝒲 := by
  obtain ⟨U0, U1, p1, p2, p3, p4⟩ := 𝒱
  obtain ⟨U0', U1', q1, q2, q3, q4⟩ := 𝒲
  change U0 = U0' at h0
  change U1 = U1' at h1
  subst h0
  subst h1
  rfl

theorem finrank_sectionsOf_eq_of_iso {S : Type u} [CommRing S] {X : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of S))
    (𝒱 : X.TwoAffineOpenCover) {M M' : X.Modules} (e : M ≅ M') :
    Module.finrank S (𝒱.sectionsOf x M).H0 = Module.finrank S (𝒱.sectionsOf x M').H0 ∧
      Module.finrank S (𝒱.sectionsOf x M).H1 = Module.finrank S (𝒱.sectionsOf x M').H1 := by
  obtain ⟨𝒱', hU0, hU1, ⟨e0⟩, ⟨e1⟩⟩ := Scheme.TwoAffineOpenCover.exists_linearEquiv_sectionsOf_of_iso x x (Iso.refl X)
    (Category.id_comp x) 𝒱 M' M (e ≪≫ ((Scheme.Modules.pullbackId X).app M').symm)
  have h𝒱 : 𝒱' = 𝒱 := twoAffineOpenCover_ext (hU0.trans (Scheme.Hom.id_preimage _)) (hU1.trans (Scheme.Hom.id_preimage _))
  subst h𝒱
  exact ⟨e0.finrank_eq, e1.finrank_eq⟩

lemma locallyOfFiniteType_Spec_algebraMap (A₀ : Type u) [CommRing A₀] [Algebra R A₀] [Algebra.FiniteType R A₀] :
    LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap R A₀))) := by
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), CommRingCat.hom_ofHom]
  exact RingHom.finiteType_algebraMap.mpr ‹_›

lemma specOverOfSubalgebra_comp_specOverOfLE {A : Type u} [CommRing A] [Algebra R A] (A₀ A₁ : Subalgebra R A)
    (h : A₀ ≤ A₁) : specOverOfSubalgebra R A₁ ≫ specOverOfLE R A₀ A₁ h = specOverOfSubalgebra R A₀ := by
  ext : 1
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  rfl

lemma exists_geometricPoint (A : Type u) [CommRing A] (P : Spec (CommRingCat.of A)) :
    ∃ (k : Type u) (_ : Field k) (_ : IsAlgClosed k) (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A)),
      Set.range ⇑s ⊆ {P} := by
  refine ⟨AlgebraicClosure P.asIdeal.ResidueField, inferInstance, inferInstance,
    Spec.map (CommRingCat.ofHom ((algebraMap P.asIdeal.ResidueField (AlgebraicClosure P.asIdeal.ResidueField)).comp
      (algebraMap A P.asIdeal.ResidueField))), ?_⟩
  rintro _ ⟨p, rfl⟩
  obtain rfl : p = IsLocalRing.closedPoint _ := Subsingleton.elim _ _
  rw [Set.mem_singleton_iff]
  apply PrimeSpectrum.ext
  change Ideal.comap _ (IsLocalRing.maximalIdeal _) = P.asIdeal
  rw [IsLocalRing.maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot, CommRingCat.hom_ofHom, ← RingHom.comap_ker,
    (RingHom.injective_iff_ker_eq_bot _).mp (algebraMap P.asIdeal.ResidueField _).injective,
    ← RingHom.ker_eq_comap_bot, Ideal.ker_algebraMap_residueField]

theorem exists_algebra_eq_specMap_comp_specMap {A : Type u} [CommRing A] (𝔭 : PrimeSpectrum A) {k : Type u} [Field k]
    (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A)) (hs : s (IsLocalRing.closedPoint k) = 𝔭) :
    ∃ (_ : Algebra 𝔭.asIdeal.ResidueField k),
      s = Scheme.TwoAffineOpenCover.specMap 𝔭.asIdeal.ResidueField k ≫
        Scheme.TwoAffineOpenCover.specMap A 𝔭.asIdeal.ResidueField := by
  obtain ⟨φ, rfl⟩ : ∃ φ : A →+* k, Spec.map (CommRingCat.ofHom φ) = s :=
    ⟨(Spec.preimage s).hom, by rw [CommRingCat.ofHom_hom, Spec.map_preimage]⟩
  have hker : 𝔭.asIdeal = RingHom.ker φ := by
    rw [← hs]
    change Ideal.comap φ (IsLocalRing.maximalIdeal k) = RingHom.ker φ
    rw [IsLocalRing.maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot]
  have hunit : 𝔭.asIdeal.primeCompl ≤ Submonoid.comap φ (IsUnit.submonoid k) := fun a ha => by
    simp only [Submonoid.mem_comap, IsUnit.mem_submonoid_iff, isUnit_iff_ne_zero]
    exact fun h0 => ha (show a ∈ 𝔭.asIdeal by rw [hker]; exact RingHom.mem_ker.mpr h0)
  let ψ : 𝔭.asIdeal.ResidueField →+* k := Ideal.ResidueField.lift 𝔭.asIdeal φ hker.le hunit
  let : Algebra 𝔭.asIdeal.ResidueField k := ψ.toAlgebra
  have hcomp : (algebraMap 𝔭.asIdeal.ResidueField k).comp (algebraMap A 𝔭.asIdeal.ResidueField) = φ := by
    ext a
    exact Ideal.ResidueField.lift_algebraMap 𝔭.asIdeal φ hker.le hunit a
  refine ⟨ψ.toAlgebra, ?_⟩
  rw [Scheme.TwoAffineOpenCover.specMap, Scheme.TwoAffineOpenCover.specMap, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, hcomp]

variable {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)

theorem isAlgEquivZero_fibre_pullbackAlong {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    {t' : T' ⟶ Spec (CommRingCat.of R)} (ψ : SchemeHomOver t' t) (M : RigidifiedLineBundle c ε t)
    {k : Type u} [Field k] (s' : Spec (CommRingCat.of k) ⟶ T')
    (h : IsAlgEquivZero (fibreAt c t (s' ≫ ψ.1)) (fibreModule c t (s' ≫ ψ.1) M.L)) :
    IsAlgEquivZero (fibreAt c t' s') (fibreModule c t' s' (M.pullbackAlong ψ).L) := by
  have hψ : pullback.snd c t' ≫ ψ.1 = baseChangeSnd c ψ ≫ pullback.snd c t := by
    simp only [baseChangeSnd, pullback.lift_snd]
  let e : Limits.pullback (pullback.snd c t') s' ⟶ Limits.pullback (pullback.snd c t) (s' ≫ ψ.1) :=
    pullback.map _ _ _ _ (baseChangeSnd c ψ) (𝟙 _) ψ.1 hψ (by simp)
  have he : e ≫ fibreAt c t (s' ≫ ψ.1) = fibreAt c t' s' := by
    simp only [e, fibreAt, pullback.lift_snd, Category.comp_id]
  have hfst : e ≫ pullback.fst (pullback.snd c t) (s' ≫ ψ.1) =
      pullback.fst (pullback.snd c t') s' ≫ baseChangeSnd c ψ := by
    simp only [e, pullback.lift_fst]
  refine IsAlgEquivZero.of_iso ?_ (h.pullback e he)
  exact (Scheme.Modules.pullbackComp _ _).app M.L ≪≫
    (Scheme.Modules.pullbackCongr hfst).app M.L ≪≫
    ((Scheme.Modules.pullbackComp _ _).app M.L).symm

theorem isAlgEquivZero_fibre_of_pullbackAlong {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    {t' : T' ⟶ Spec (CommRingCat.of R)} (ψ : SchemeHomOver t' t) (M : RigidifiedLineBundle c ε t)
    {k : Type u} [Field k] (s' : Spec (CommRingCat.of k) ⟶ T')
    (h : IsAlgEquivZero (fibreAt c t' s') (fibreModule c t' s' (M.pullbackAlong ψ).L)) :
    IsAlgEquivZero (fibreAt c t (s' ≫ ψ.1)) (fibreModule c t (s' ≫ ψ.1) M.L) := by

  have hbc : IsPullback (baseChangeSnd c ψ) (pullback.snd c t') (pullback.snd c t) ψ.1 := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback c t)
    rw [show baseChangeSnd c ψ ≫ pullback.fst c t = pullback.fst c t' from
      (pullback.lift_fst _ _ _).trans (Category.comp_id _), ψ.2]
    exact IsPullback.of_hasPullback c t'

  have hP : IsPullback (pullback.fst (pullback.snd c t') s' ≫ baseChangeSnd c ψ) (pullback.snd (pullback.snd c t') s')
      (pullback.snd c t) (s' ≫ ψ.1) :=
    (IsPullback.of_hasPullback (pullback.snd c t') s').paste_horiz hbc
  let e := hP.isoPullback.inv
  have he : e ≫ fibreAt c t' s' = fibreAt c t (s' ≫ ψ.1) := hP.isoPullback_inv_snd
  refine IsAlgEquivZero.of_iso ?_ (h.pullback e he)
  exact (Scheme.Modules.pullbackComp _ _).app _ ≪≫
    (Scheme.Modules.pullbackComp _ _).app M.L ≪≫
    (Scheme.Modules.pullbackCongr (by rw [Category.assoc]; exact hP.isoPullback_inv_fst)).app M.L

theorem isAlgEquivZero_fibre_of_isAlgEquivZero_fibre [IsNoetherianRing R] [IsProper c] [SmoothOfRelativeDimension 1 c]
    [GeometricallyIntegral c] (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    (A₀ : Type u) [CommRing A₀] [Algebra R A₀] [Algebra.FiniteType R A₀]
    (L : RigidifiedLineBundle c ε (Spec.map (CommRingCat.ofHom (algebraMap R A₀))))
    (P : Spec (CommRingCat.of A₀))
    {k₁ : Type u} [Field k₁] [IsAlgClosed k₁] (s₁ : Spec (CommRingCat.of k₁) ⟶ Spec (CommRingCat.of A₀))
    (hs₁ : Set.range ⇑s₁ ⊆ {P})
    (h₁ : IsAlgEquivZero (fibreAt c _ s₁) (fibreModule c (Spec.map (CommRingCat.ofHom (algebraMap R A₀))) s₁ L.L))
    {k₂ : Type u} [Field k₂] [IsAlgClosed k₂] (s₂ : Spec (CommRingCat.of k₂) ⟶ Spec (CommRingCat.of A₀))
    (hs₂ : Set.range ⇑s₂ ⊆ {P}) :
    IsAlgEquivZero (fibreAt c _ s₂) (fibreModule c (Spec.map (CommRingCat.ofHom (algebraMap R A₀))) s₂ L.L) := by

  obtain ⟨_, rfl⟩ := exists_algebra_eq_specMap_comp_specMap (A := A₀) P s₁ (hs₁ ⟨_, rfl⟩)
  obtain ⟨_, rfl⟩ := exists_algebra_eq_specMap_comp_specMap (A := A₀) P s₂ (hs₂ ⟨_, rfl⟩)

  obtain ⟨𝔉, -⟩ := h𝔉 0
  let : Algebra R P.asIdeal.ResidueField := ((algebraMap A₀ P.asIdeal.ResidueField).comp (algebraMap R A₀)).toAlgebra
  have hRκ : Scheme.TwoAffineOpenCover.specMap R P.asIdeal.ResidueField ≫ 𝟙 _ =
      Scheme.TwoAffineOpenCover.specMap A₀ P.asIdeal.ResidueField ≫ Spec.map (CommRingCat.ofHom (algebraMap R A₀)) := by
    rw [Category.comp_id, Scheme.TwoAffineOpenCover.specMap, Scheme.TwoAffineOpenCover.specMap, ← Spec.map_comp]
    rfl
  let g' : pullback c (Scheme.TwoAffineOpenCover.specMap R P.asIdeal.ResidueField) ⟶
      pullback c (Spec.map (CommRingCat.ofHom (algebraMap R A₀))) :=
    pullback.map _ _ _ _ (𝟙 C) (Scheme.TwoAffineOpenCover.specMap A₀ P.asIdeal.ResidueField) (𝟙 _) (by simp) hRκ
  have hcart : IsPullback g' (pullback.snd c (Scheme.TwoAffineOpenCover.specMap R P.asIdeal.ResidueField))
      (pullback.snd c (Spec.map (CommRingCat.ofHom (algebraMap R A₀))))
      (Scheme.TwoAffineOpenCover.specMap A₀ P.asIdeal.ResidueField) := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback c _)
    rw [show g' ≫ pullback.fst c _ = pullback.fst c _ from (pullback.lift_fst _ _ _).trans (Category.comp_id _),
      ← Category.comp_id (Scheme.TwoAffineOpenCover.specMap R P.asIdeal.ResidueField), hRκ]
    exact IsPullback.of_hasPullback c _
  obtain ⟨𝒲₀, -, -⟩ := exists_twoAffineOpenCover_fibre_linearEquiv_sectionsOf_of_isPullback c
    (Spec.map (CommRingCat.ofHom (algebraMap R A₀))) L.L (Scheme.TwoAffineOpenCover.specMap A₀ P.asIdeal.ResidueField)
    (pullback.snd c (Scheme.TwoAffineOpenCover.specMap R P.asIdeal.ResidueField)) g' hcart
    ((Scheme.Modules.pullback g').obj L.L) (Iso.refl _)
    (𝔉.twoAffineOpenCover.pullback c P.asIdeal.ResidueField)

  obtain ⟨𝒲₁, h𝒲₁⟩ := exists_twoAffineOpenCover_fibre_finrank_H0_eq_and_finrank_H1_eq c
    (Spec.map (CommRingCat.ofHom (algebraMap R A₀))) (Scheme.TwoAffineOpenCover.specMap A₀ P.asIdeal.ResidueField) 𝒲₀ k₁
  obtain ⟨𝒲₂, h𝒲₂⟩ := exists_twoAffineOpenCover_fibre_finrank_H0_eq_and_finrank_H1_eq c
    (Spec.map (CommRingCat.ofHom (algebraMap R A₀))) (Scheme.TwoAffineOpenCover.specMap A₀ P.asIdeal.ResidueField) 𝒲₀ k₂
  obtain ⟨hL0₁, hL1₁⟩ := h𝒲₁ L.L L.isInvertible
  obtain ⟨hO0₁, hO1₁⟩ := h𝒲₁ (SheafOfModules.unit (pullback c (Spec.map (CommRingCat.ofHom (algebraMap R A₀)))).ringCatSheaf) (Scheme.Modules.isInvertible_unit _)
  obtain ⟨hL0₂, hL1₂⟩ := h𝒲₂ L.L L.isInvertible
  obtain ⟨hO0₂, hO1₂⟩ := h𝒲₂ (SheafOfModules.unit (pullback c (Spec.map (CommRingCat.ofHom (algebraMap R A₀)))).ringCatSheaf) (Scheme.Modules.isInvertible_unit _)

  have := smoothOfRelativeDimension_isStableUnderBaseChange 1
  have hsm : SmoothOfRelativeDimension 1 (pullback.snd c (Spec.map (CommRingCat.ofHom (algebraMap R A₀)))) :=
    MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1) _ _ inferInstance
  have inst : ∀ {k : Type u} [Field k] (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A₀)),
      IsProper (fibreAt c (Spec.map (CommRingCat.ofHom (algebraMap R A₀))) s) ∧
      SmoothOfRelativeDimension 1 (fibreAt c (Spec.map (CommRingCat.ofHom (algebraMap R A₀))) s) ∧
      IsIntegral (pullback (pullback.snd c (Spec.map (CommRingCat.ofHom (algebraMap R A₀)))) s) := by
    intro k _ s
    have : GeometricallyIntegral (fibreAt c (Spec.map (CommRingCat.ofHom (algebraMap R A₀))) s) := by
      unfold fibreAt; infer_instance
    refine ⟨by unfold fibreAt; infer_instance,
      by unfold fibreAt; exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1) _ _ hsm, ?_⟩
    exact GeometricallyIntegral.isIntegral_of_subsingleton (fibreAt c (Spec.map (CommRingCat.ofHom (algebraMap R A₀))) s)
  obtain ⟨hp₁, hs₁', hi₁⟩ := inst (Scheme.TwoAffineOpenCover.specMap P.asIdeal.ResidueField k₁ ≫
    Scheme.TwoAffineOpenCover.specMap A₀ P.asIdeal.ResidueField)
  obtain ⟨hp₂, hs₂', hi₂⟩ := inst (Scheme.TwoAffineOpenCover.specMap P.asIdeal.ResidueField k₂ ≫
    Scheme.TwoAffineOpenCover.specMap A₀ P.asIdeal.ResidueField)

  have hu₁ := finrank_sectionsOf_eq_of_iso (fibreAt c (Spec.map (CommRingCat.ofHom (algebraMap R A₀))) (Scheme.TwoAffineOpenCover.specMap P.asIdeal.ResidueField k₁ ≫ Scheme.TwoAffineOpenCover.specMap A₀ P.asIdeal.ResidueField)) 𝒲₁
    (M := fibreModule c (Spec.map (CommRingCat.ofHom (algebraMap R A₀))) (Scheme.TwoAffineOpenCover.specMap P.asIdeal.ResidueField k₁ ≫ Scheme.TwoAffineOpenCover.specMap A₀ P.asIdeal.ResidueField) (SheafOfModules.unit (pullback c (Spec.map (CommRingCat.ofHom (algebraMap R A₀)))).ringCatSheaf))
    (Scheme.Modules.pullbackUnitIso _)
  have hu₂ := finrank_sectionsOf_eq_of_iso (fibreAt c (Spec.map (CommRingCat.ofHom (algebraMap R A₀))) (Scheme.TwoAffineOpenCover.specMap P.asIdeal.ResidueField k₂ ≫ Scheme.TwoAffineOpenCover.specMap A₀ P.asIdeal.ResidueField)) 𝒲₂
    (M := fibreModule c (Spec.map (CommRingCat.ofHom (algebraMap R A₀))) (Scheme.TwoAffineOpenCover.specMap P.asIdeal.ResidueField k₂ ≫ Scheme.TwoAffineOpenCover.specMap A₀ P.asIdeal.ResidueField) (SheafOfModules.unit (pullback c (Spec.map (CommRingCat.ofHom (algebraMap R A₀)))).ringCatSheaf))
    (Scheme.Modules.pullbackUnitIso _)
  obtain ⟨hu0₁, hu1₁⟩ := hu₁
  obtain ⟨hu0₂, hu1₂⟩ := hu₂
  have hχ₁ := (isAlgEquivZero_iff_eulerChar_sectionsOf_eq k₁ (fibreAt c (Spec.map (CommRingCat.ofHom (algebraMap R A₀))) (Scheme.TwoAffineOpenCover.specMap P.asIdeal.ResidueField k₁ ≫ Scheme.TwoAffineOpenCover.specMap A₀ P.asIdeal.ResidueField))
    (fibreModule c (Spec.map (CommRingCat.ofHom (algebraMap R A₀))) (Scheme.TwoAffineOpenCover.specMap P.asIdeal.ResidueField k₁ ≫ Scheme.TwoAffineOpenCover.specMap A₀ P.asIdeal.ResidueField) L.L) (L.isInvertible.pullback _) 𝒲₁).mp h₁
  refine (isAlgEquivZero_iff_eulerChar_sectionsOf_eq k₂ (fibreAt c (Spec.map (CommRingCat.ofHom (algebraMap R A₀))) (Scheme.TwoAffineOpenCover.specMap P.asIdeal.ResidueField k₂ ≫ Scheme.TwoAffineOpenCover.specMap A₀ P.asIdeal.ResidueField))
    (fibreModule c (Spec.map (CommRingCat.ofHom (algebraMap R A₀))) (Scheme.TwoAffineOpenCover.specMap P.asIdeal.ResidueField k₂ ≫ Scheme.TwoAffineOpenCover.specMap A₀ P.asIdeal.ResidueField) L.L) (L.isInvertible.pullback _) 𝒲₂).mpr ?_
  omega

theorem exists_fg_preimage_eq_top {A : Type u} [CommRing A] [Algebra R A] (A₀ : Subalgebra R A) (hA₀ : A₀.FG)
    (W : (Spec (CommRingCat.of ↥A₀)).Opens) (hW : Spec.map (CommRingCat.ofHom A₀.val.toRingHom) ⁻¹ᵁ W = ⊤) :
    ∃ (A₁ : Subalgebra R A) (_ : A₁.FG) (hle : A₀ ≤ A₁),
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle).toRingHom) ⁻¹ᵁ W = ⊤ := by
  obtain ⟨hc⟩ := FGSubalgebra.nonempty_isLimit_specCone R A
  obtain ⟨j, f, hf⟩ := exists_map_eq_top (FGSubalgebra.specDiagram R A) (FGSubalgebra.specCone R A) hc
    (i := op ⟨A₀, hA₀⟩) W hW
  exact ⟨j.unop.1, j.unop.2, f.unop.le, hf⟩

end AlgebraicGeometry.RelPicard.LfpPicSurj

open AlgebraicGeometry.RelPicard.LfpPicSurj in

theorem solution
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m) :
    IsLocallyFinitePresentationSurj (relSubPicPresheaf c ε (algEquivZeroCut c ε)) := by
  classical
  intro A _ _ x
  obtain ⟨𝔉, -⟩ := h𝔉 0

  obtain ⟨A₀, hA₀, y₀, hy₀⟩ := isLocallyFinitePresentationSurj_relPicardPresheaf R 𝔉.twoAffineOpenCover c ε A x.1
  obtain ⟨L₀, rfl⟩ := Quotient.exists_rep y₀
  have : Algebra.FiniteType R ↥A₀ := (Subalgebra.fg_iff_finiteType A₀).mp hA₀
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap R ↥A₀))) :=
    locallyOfFiniteType_Spec_algebraMap ↥A₀
  have : LocallyOfFiniteType (unop (op (specOver R ↥A₀))).hom := locallyOfFiniteType_Spec_algebraMap ↥A₀

  have hx2 : FibrewiseAlgEquivZero (L₀.pullbackAlong ⟨(specOverOfSubalgebra R A₀).left, Over.w _⟩) := by
    have h2 := x.2
    rw [← hy₀] at h2
    exact h2

  let W : (Spec (CommRingCat.of ↥A₀)).Opens :=
    ⟨{P | ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of ↥A₀)),
        Set.range ⇑s ⊆ {P} → IsAlgEquivZero (fibreAt c _ s)
          (fibreModule c (Spec.map (CommRingCat.ofHom (algebraMap R ↥A₀))) s L₀.L)},
      isOpen_setOf_isAlgEquivZero_fibre R c ε h𝔉 _ L₀⟩

  have himg : Spec.map (CommRingCat.ofHom A₀.val.toRingHom) ⁻¹ᵁ W = ⊤ := by
    refine top_le_iff.mp fun Q _ => ?_
    obtain ⟨k, _, _, s, hs⟩ := exists_geometricPoint A Q
    intro k' _ _ s' hs'
    refine isAlgEquivZero_fibre_of_isAlgEquivZero_fibre c ε h𝔉 ↥A₀ L₀ _
      (s ≫ Spec.map (CommRingCat.ofHom A₀.val.toRingHom)) ?_ ?_ s' hs'
    · rintro _ ⟨p, rfl⟩
      exact congrArg (Spec.map (CommRingCat.ofHom A₀.val.toRingHom)) (hs ⟨p, rfl⟩)
    · exact isAlgEquivZero_fibre_of_pullbackAlong c ε ⟨(specOverOfSubalgebra R A₀).left, Over.w _⟩ L₀ s (hx2 k s)

  obtain ⟨A₁, hA₁, hle, hW⟩ := exists_fg_preimage_eq_top A₀ hA₀ W himg

  refine ⟨A₁, hA₁, ⟨(relPicardPresheaf c ε).map (specOverOfLE R A₀ A₁ hle).op (Quotient.mk _ L₀), ?_⟩, ?_⟩
  · show FibrewiseAlgEquivZero (L₀.pullbackAlong ⟨(specOverOfLE R A₀ A₁ hle).left, Over.w _⟩)
    intro k _ _ s₁
    have hP : (specOverOfLE R A₀ A₁ hle).left (s₁ (IsLocalRing.closedPoint k)) ∈ W := by
      have : s₁ (IsLocalRing.closedPoint k) ∈ (⊤ : (Spec (CommRingCat.of ↥A₁)).Opens) := trivial
      rwa [← hW] at this
    refine isAlgEquivZero_fibre_pullbackAlong c ε _ L₀ s₁ (hP k (s₁ ≫ (specOverOfLE R A₀ A₁ hle).left) ?_)
    rintro _ ⟨p, rfl⟩
    obtain rfl : p = IsLocalRing.closedPoint k := Subsingleton.elim _ _
    rfl
  · apply Subtype.ext
    change (relPicardPresheaf c ε).map (specOverOfSubalgebra R A₁).op
        ((relPicardPresheaf c ε).map (specOverOfLE R A₀ A₁ hle).op (Quotient.mk _ L₀)) = x.1
    rw [← types_comp_apply _ ((relPicardPresheaf c ε).map _), ← Functor.map_comp, ← op_comp,
      specOverOfSubalgebra_comp_specOverOfLE]
    exact hy₀
end PicardZeroLimitSurjectivity
end FermatProofs
section


universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra
  AlgebraicGeometry.AffineLimit

theorem AlgebraicGeometry.RelPicard.isLocallyFinitePresentationSurj_relSubPicPresheaf_algEquivZeroCut
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m) :
    IsLocallyFinitePresentationSurj (relSubPicPresheaf c ε (algEquivZeroCut c ε)) := by p2m_exact_reverting @_root_.FermatProofs.PicardZeroLimitSurjectivity.solution
end
