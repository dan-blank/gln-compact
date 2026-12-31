import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.BirationalGroupLaws.NeronGraphClosure
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.BirationalGroupLaws.NeronGluingTranslateDenseOpen
section
namespace FermatProofs.NeronOpenImmersionOfExtension

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace DomainExtensionOpenImmersion

section General

theorem eq_univ_of_dense_subset {X : Type*} [TopologicalSpace X] {S C : Set X} (hS : Dense S)
    (hC : IsClosed C) (h : S ⊆ C) : C = Set.univ :=
  Set.eq_univ_of_univ_subset ((hS.closure_eq ▸ closure_minimal h hC :))

end General

section Graph

variable {R : Type u} [CommRing R] {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
variable (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)
variable (D : (pullback y y).Opens) (hUD : U ≤ D) (M : SchemeHomOver (D.ι ≫ pullback.fst y y ≫ y) y)
variable (hM : (pullback y y).homOfLE hUD ≫ M.1 = m.1)

open FermatProofs.NeronGraphClosureUniqueness.GraphClosureInjectivity (Y3)
abbrev auxiliaryConstruction₅ : (U : Scheme.{u}) ⟶ Y3 y :=
  pullback.lift (f := pullback.fst y y ≫ y) (g := y) U.ι m.1 m.2.symm

abbrev extendedMulGraph : (D : Scheme.{u}) ⟶ Y3 y :=
  pullback.lift (f := pullback.fst y y ≫ y) (g := y) D.ι M.1 M.2.symm

include hM in
theorem homOfLE_extendedMulGraph : (pullback y y).homOfLE hUD ≫ extendedMulGraph y D M = auxiliaryConstruction₅ y U m := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Scheme.homOfLE_ι]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hM]

theorem dense_range_homOfLE (hU : Dense (U : Set ↑(pullback y y))) :
    Dense (Set.range ((pullback y y).homOfLE hUD).base) := by
  have h1 : Set.range ((pullback y y).homOfLE hUD).base = D.ι.base ⁻¹' (U : Set ↑(pullback y y)) := by
    ext d
    constructor
    · rintro ⟨u, rfl⟩
      rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, Scheme.homOfLE_ι, Scheme.Opens.ι_apply]
      exact u.2
    · intro hd
      rw [Set.mem_preimage, Scheme.Opens.ι_apply] at hd
      refine ⟨⟨d.1, hd⟩, ?_⟩
      apply D.ι.isOpenEmbedding.injective
      rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι, Scheme.Opens.ι_apply, Scheme.Opens.ι_apply]
  rw [h1]
  exact hU.preimage D.ι.isOpenMap

include hM in

theorem range_extendedMulGraph_subset_closure (hU : Dense (U : Set ↑(pullback y y))) :
    Set.range (extendedMulGraph y D M).base ⊆ closure (Set.range (auxiliaryConstruction₅ y U m).base) := by
  have hC : (extendedMulGraph y D M).base ⁻¹' closure (Set.range (auxiliaryConstruction₅ y U m).base) = Set.univ := by
    refine eq_univ_of_dense_subset (dense_range_homOfLE y U D hUD hU) (isClosed_closure.preimage
      (extendedMulGraph y D M).base.hom.continuous) ?_
    rintro _ ⟨u, rfl⟩
    rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, homOfLE_extendedMulGraph y U m D hUD M hM]
    exact subset_closure ⟨u, rfl⟩
  rintro _ ⟨d, rfl⟩
  have : d ∈ (extendedMulGraph y D M).base ⁻¹' closure (Set.range (auxiliaryConstruction₅ y U m).base) := by rw [hC]; trivial
  exact this

abbrev PhiM : (D : Scheme.{u}) ⟶ pullback y y :=
  pullback.lift (f := y) (g := y) (D.ι ≫ pullback.fst y y) M.1 ((Category.assoc _ _ _).trans M.2.symm)

abbrev p13 : Y3 y ⟶ pullback y y :=
  pullback.lift (f := y) (g := y)
    (pullback.fst (pullback.fst y y ≫ y) y ≫ pullback.fst y y) (pullback.snd (pullback.fst y y ≫ y) y)
    (by rw [Category.assoc]; exact pullback.condition)

abbrev p23 : Y3 y ⟶ pullback y y :=
  pullback.lift (f := y) (g := y)
    (pullback.fst (pullback.fst y y ≫ y) y ≫ pullback.snd y y) (pullback.snd (pullback.fst y y ≫ y) y)
    (by rw [Category.assoc, ← pullback.condition (f := y) (g := y)]; exact pullback.condition)

theorem extendedMulGraph_proj13 : extendedMulGraph y D M ≫ p13 y = PhiM y D M :=
  _root_.FermatProofs.NeronGraphClosureImmersion.GraphClosureOpenImmersion.graph_proj13 y D M

open FermatProofs.NeronTranslateGluingDenseFibres.BirationalGroupLaw (Psi)
theorem extendedMulGraph_proj23 : extendedMulGraph y D M ≫ p23 y ≫ (pullbackSymmetry y y).hom = Psi y D M := by
  apply pullback.hom_ext
  · simp only [Category.assoc, pullbackSymmetry_hom_comp_fst, pullback.lift_fst, pullback.lift_snd]
  · simp only [Category.assoc, pullbackSymmetry_hom_comp_snd, pullback.lift_fst, pullback.lift_snd,
      pullback.lift_fst_assoc]

open FermatProofs.NeronTranslateGluingQuasiFinite.GlueTranslateLawGraph (exists_lift_of_isClosedImmersion)
theorem exists_isOpenImmersion_comp_eq_extendedMulGraph [IsReduced (D : Scheme.{u})] {G : Scheme.{u}} (γ : G ⟶ Y3 y)
    [IsClosedImmersion γ] [IsOpenImmersion (γ ≫ pullback.fst (pullback.fst y y ≫ y) y)]
    (h : Set.range (extendedMulGraph y D M).base ⊆ Set.range γ.base) :
    ∃ g : (D : Scheme.{u}) ⟶ G, IsOpenImmersion g ∧ g ≫ γ = extendedMulGraph y D M := by
  obtain ⟨g, hg⟩ := exists_lift_of_isClosedImmersion (extendedMulGraph y D M) γ h
  have hgι : g ≫ (γ ≫ pullback.fst (pullback.fst y y ≫ y) y) = D.ι := by
    rw [← Category.assoc, hg, pullback.lift_fst]
  have : IsOpenImmersion (g ≫ (γ ≫ pullback.fst (pullback.fst y y ≫ y) y)) := by
    rw [hgι]; infer_instance
  exact ⟨g, IsOpenImmersion.of_comp g (γ ≫ pullback.fst (pullback.fst y y ≫ y) y), hg⟩

theorem isOpenImmersion_extendedLeftShear_of_graph {G : Scheme.{u}} (γ : G ⟶ Y3 y) (g : (D : Scheme.{u}) ⟶ G)
    [IsOpenImmersion g] (hg : g ≫ γ = extendedMulGraph y D M) [IsOpenImmersion (γ ≫ p13 y)] :
    IsOpenImmersion (PhiM y D M) := by
  have h : PhiM y D M = g ≫ (γ ≫ p13 y) := by rw [← extendedMulGraph_proj13, ← hg, Category.assoc]
  rw [h]
  infer_instance

theorem isOpenImmersion_extendedRightShear_of_graph {G : Scheme.{u}} (γ : G ⟶ Y3 y) (g : (D : Scheme.{u}) ⟶ G)
    [IsOpenImmersion g] (hg : g ≫ γ = extendedMulGraph y D M) [IsOpenImmersion (γ ≫ p23 y)] :
    IsOpenImmersion (Psi y D M) := by
  have h : Psi y D M = g ≫ (γ ≫ p23 y) ≫ (pullbackSymmetry y y).hom := by
    rw [← extendedMulGraph_proj23, ← hg]; simp only [Category.assoc]
  rw [h]
  infer_instance

theorem homOfLE_extendedLeftShear (hM : (pullback y y).homOfLE hUD ≫ M.1 = m.1) :
    (pullback y y).homOfLE hUD ≫ PhiM y D M =
      pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1 ((Category.assoc _ _ _).trans m.2.symm) := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Scheme.homOfLE_ι_assoc]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hM]

theorem homOfLE_extendedRightShear (hM : (pullback y y).homOfLE hUD ≫ M.1 = m.1) :
    (pullback y y).homOfLE hUD ≫ Psi y D M =
      pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
        (m.2.trans (by rw [Category.assoc, pullback.condition])) := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, hM]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Scheme.homOfLE_ι_assoc]

theorem range_comp_subset {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    Set.range (f ≫ g).base ⊆ Set.range g.base := by
  rintro _ ⟨a, rfl⟩
  exact ⟨f.base a, (Scheme.Hom.comp_apply f g a).symm⟩

end Graph

section Assoc

variable {R : Type u} [CommRing R] {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
variable (D : (pullback y y).Opens) (M : SchemeHomOver (D.ι ≫ pullback.fst y y ≫ y) y)

open FermatProofs.NeronOpenImmersionOfQuasiFinite.QuasiFiniteShearOpenImmersion (Q12 Q23)
@[reassoc]
theorem Q12_snd : Q12 y D ≫ D.ι ≫ pullback.snd y y = Q23 y D ≫ D.ι ≫ pullback.fst y y :=
  pullback.condition

@[reassoc]
theorem fst_y : pullback.fst y y ≫ y = pullback.snd y y ≫ y :=
  pullback.condition

@[reassoc]
theorem M_y : M.1 ≫ y = D.ι ≫ pullback.fst y y ≫ y := M.2

@[reassoc]
theorem A0_cond : pullback.fst (D.ι ≫ pullback.snd y y) (pullback.fst y y) ≫ D.ι ≫ pullback.snd y y =
    pullback.snd (D.ι ≫ pullback.snd y y) (pullback.fst y y) ≫ pullback.fst y y :=
  pullback.condition

@[reassoc]
theorem B0_cond : pullback.fst M.1 (pullback.fst y y) ≫ M.1 =
    pullback.snd M.1 (pullback.fst y y) ≫ pullback.fst y y :=
  pullback.condition

open FermatProofs.NeronOpenImmersionOfQuasiFinite.QuasiFiniteShearOpenImmersion (backwardMap_comp_forwardMap forwardMap_comp_backwardMap kA kB)
scoped instance : IsIso (kA y D M) := ⟨kB y D M, forwardMap_comp_backwardMap y D M, backwardMap_comp_forwardMap y D M⟩

@[reassoc]
theorem A0'_cond : pullback.fst (pullback.snd y y) (D.ι ≫ pullback.fst y y) ≫ pullback.snd y y =
    pullback.snd (pullback.snd y y) (D.ι ≫ pullback.fst y y) ≫ D.ι ≫ pullback.fst y y :=
  pullback.condition

@[reassoc]
theorem B0'_cond : pullback.fst (pullback.snd y y) M.1 ≫ pullback.snd y y =
    pullback.snd (pullback.snd y y) M.1 ≫ M.1 :=
  pullback.condition

open FermatProofs.NeronOpenImmersionOfQuasiFinite.QuasiFiniteShearOpenImmersion (kA' kA'_kB' kB' kB'_kA')
scoped instance : IsIso (kA' y D M) := ⟨kB' y D M, kA'_kB' y D M, kB'_kA' y D M⟩

variable (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)
variable (hUD : U ≤ D) (hM : (pullback y y).homOfLE hUD ≫ M.1 = m.1)

variable (hassoc : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
        (u v p q : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y)),
      u.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ U.ι ≫ pullback.fst y y →
      p.1 ≫ U.ι ≫ pullback.fst y y = u.1 ≫ m.1 → p.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ U.ι ≫ pullback.snd y y →
      q.1 ≫ U.ι ≫ pullback.fst y y = u.1 ≫ U.ι ≫ pullback.fst y y → q.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ m.1 →
      p.1 ≫ m.1 = q.1 ≫ m.1)

end Assoc

end DomainExtensionOpenImmersion
p2m_reactivate "FermatProofs.NeronOpenImmersionOfExtension.DomainExtensionOpenImmersion"

open FermatProofs.NeronTranslateGluingDenseFibres.BirationalGroupLaw (Psi)
theorem _root_.NeronModelInfra.isOpenImmersion_lift_and_forall_comp_eq_of_homOfLE_comp_eq_of_forall_dense_preimage_fibre
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
    [Smooth y] [IsSeparated y] [LocallyOfFiniteType y] [QuasiCompact y]
    (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)
    (hU₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (U : Set ↑(pullback y y))))
    (hU₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (U : Set ↑(pullback y y))))
    (hΦ : IsOpenImmersion
      (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
            ((Category.assoc _ _ _).trans m.2.symm)))
    (hΦ₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
            ((Category.assoc _ _ _).trans m.2.symm)).base)))
    (hΦ₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
            ((Category.assoc _ _ _).trans m.2.symm)).base)))
    (hΨ : IsOpenImmersion
      (pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))))
    (hΨ₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))).base)))
    (hΨ₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
            (m.2.trans (by rw [Category.assoc, pullback.condition]))).base)))
    (hassoc : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
        (u v p q : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y)),
      u.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ U.ι ≫ pullback.fst y y →
      p.1 ≫ U.ι ≫ pullback.fst y y = u.1 ≫ m.1 → p.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ U.ι ≫ pullback.snd y y →
      q.1 ≫ U.ι ≫ pullback.fst y y = u.1 ≫ U.ι ≫ pullback.fst y y → q.1 ≫ U.ι ≫ pullback.snd y y = v.1 ≫ m.1 →
      p.1 ≫ m.1 = q.1 ≫ m.1)
    (D : (pullback y y).Opens) (hUD : U ≤ D)
    (M : SchemeHomOver (D.ι ≫ pullback.fst y y ≫ y) y)
    (hM : (pullback y y).homOfLE hUD ≫ M.1 = m.1) :
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (D : Set ↑(pullback y y)))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (D : Set ↑(pullback y y)))) ∧
      IsOpenImmersion
          (pullback.lift (f := y) (g := y) (D.ι ≫ pullback.fst y y) M.1
            ((Category.assoc _ _ _).trans M.2.symm)) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) (D.ι ≫ pullback.fst y y) M.1
            ((Category.assoc _ _ _).trans M.2.symm)).base))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) (D.ι ≫ pullback.fst y y) M.1
            ((Category.assoc _ _ _).trans M.2.symm)).base))) ∧
      IsOpenImmersion
          (pullback.lift (f := y) (g := y) M.1 (D.ι ≫ pullback.snd y y)
            (M.2.trans (by rw [Category.assoc, pullback.condition]))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) M.1 (D.ι ≫ pullback.snd y y)
            (M.2.trans (by rw [Category.assoc, pullback.condition]))).base))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) M.1 (D.ι ≫ pullback.snd y y)
            (M.2.trans (by rw [Category.assoc, pullback.condition]))).base))) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
          (u v p q : SchemeHomOver t (D.ι ≫ pullback.fst y y ≫ y)),
        u.1 ≫ D.ι ≫ pullback.snd y y = v.1 ≫ D.ι ≫ pullback.fst y y →
        p.1 ≫ D.ι ≫ pullback.fst y y = u.1 ≫ M.1 →
        p.1 ≫ D.ι ≫ pullback.snd y y = v.1 ≫ D.ι ≫ pullback.snd y y →
        q.1 ≫ D.ι ≫ pullback.fst y y = u.1 ≫ D.ι ≫ pullback.fst y y →
        q.1 ≫ D.ι ≫ pullback.snd y y = v.1 ≫ M.1 →
        p.1 ≫ M.1 = q.1 ≫ M.1) := by

  obtain ⟨G, γ, hγ, -, hrange, hq12, hq13, hq23, -⟩ :=
    NeronModelInfra.exists_isClosedImmersion_range_eq_closure_isOpenImmersion_of_forall_dense_preimage_fibre
      y U m hU₁ hU₂ hΦ hΦ₁ hΦ₂ hΨ hΨ₁ hΨ₂ hassoc
  have := hγ
  have := hq12
  have := hq13
  have := hq23

  have hU : Dense (U : Set ↑(pullback y y)) :=
    FermatProofs.NeronOpenImmersionOfQuasiFinite.QuasiFiniteShearOpenImmersion.dense_of_forall_dense_fibre (fun q => (pullback.fst y y).base q) _ hU₁
  have : IsReduced (D : Scheme.{u}) :=
    AlgebraicGeometry.Smooth.isReduced_of_isReduced_of_isLocallyNoetherian (D.ι ≫ pullback.fst y y ≫ y)

  have hsub : Set.range (DomainExtensionOpenImmersion.extendedMulGraph y D M).base ⊆ Set.range γ.base := by
    rw [hrange]
    exact DomainExtensionOpenImmersion.range_extendedMulGraph_subset_closure y U m D hUD M hM hU
  obtain ⟨g, hg, hgγ⟩ := DomainExtensionOpenImmersion.exists_isOpenImmersion_comp_eq_extendedMulGraph y D M γ hsub
  have := hg
  have hΦM : IsOpenImmersion (DomainExtensionOpenImmersion.PhiM y D M) := DomainExtensionOpenImmersion.isOpenImmersion_extendedLeftShear_of_graph y D M γ g hgγ
  have hΨM : IsOpenImmersion (Psi y D M) := DomainExtensionOpenImmersion.isOpenImmersion_extendedRightShear_of_graph y D M γ g hgγ
  have : UniversallyOpen M.1 := by
    have h : M.1 = DomainExtensionOpenImmersion.PhiM y D M ≫ pullback.snd y y := (pullback.lift_snd _ _ _).symm
    rw [h]
    infer_instance

  have hUD' : (U : Set ↑(pullback y y)) ⊆ (D : Set ↑(pullback y y)) := hUD
  have hΦr : Set.range (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.1
      ((Category.assoc _ _ _).trans m.2.symm)).base ⊆ Set.range (DomainExtensionOpenImmersion.PhiM y D M).base := by
    rw [← DomainExtensionOpenImmersion.homOfLE_extendedLeftShear y U m D hUD M hM]
    exact DomainExtensionOpenImmersion.range_comp_subset _ _
  have hΨr : Set.range (pullback.lift (f := y) (g := y) m.1 (U.ι ≫ pullback.snd y y)
      (m.2.trans (by rw [Category.assoc, pullback.condition]))).base ⊆
      Set.range (Psi y D M).base := by
    rw [← DomainExtensionOpenImmersion.homOfLE_extendedRightShear y U m D hUD M hM]
    exact DomainExtensionOpenImmersion.range_comp_subset _ _
  refine ⟨fun x => FermatProofs.NeronTranslateGluingDenseFibres.dense_fibre_mono _ hUD' x (hU₁ x),
    fun x => FermatProofs.NeronTranslateGluingDenseFibres.dense_fibre_mono _ hUD' x (hU₂ x), hΦM,
    fun x => FermatProofs.NeronTranslateGluingDenseFibres.dense_fibre_mono _ hΦr x (hΦ₁ x),
    fun x => FermatProofs.NeronTranslateGluingDenseFibres.dense_fibre_mono _ hΦr x (hΦ₂ x), hΨM,
    fun x => FermatProofs.NeronTranslateGluingDenseFibres.dense_fibre_mono _ hΨr x (hΨ₁ x),
    fun x => FermatProofs.NeronTranslateGluingDenseFibres.dense_fibre_mono _ hΨr x (hΨ₂ x), ?_⟩
  intro T t u v p q h₁ h₂ h₃ h₄ h₅
  exact FermatProofs.NeronOpenImmersionOfQuasiFinite.QuasiFiniteShearOpenImmersion.assoc_ext y D M U m hUD hM hassoc hU t u v p q h₁ h₂ h₃ h₄ h₅
end
end NeronOpenImmersionOfExtension
end FermatProofs
end
