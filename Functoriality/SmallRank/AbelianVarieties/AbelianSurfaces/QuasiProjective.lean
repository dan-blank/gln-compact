import Functoriality.SmallRank.Statements.AbelianSurfaces.GoodPrimes
import Functoriality.SmallRank.Statements.AbelianSurfaces.CommutingTorsionModularity
import Functoriality.SmallRank.LFunctions.ArtinConjecture.IntermediateStatements
import Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Proj.BasicOpenCocycle
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Morphisms.CocyclePullback
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Immersions.QuasiProjectiveFromCocycle
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Quotients.GaloisDescentQuotient
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Descent.FiniteGaloisDescentMorphisms
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Projective.AffineOpenContainingFiniteSet
import Functoriality.SmallRank.Statements.AbelianSurfaces.Modularity
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.GroupObject
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.JacobianExistenceOfFiniteBySections
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianBaseChangeToField
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Descent.DescendToFiniteSubextension
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Descent.AffineHom
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.BaseChange
import Functoriality.SmallRank.Statements.AbelianSurfaces.Defs
section
open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace AbelianSurfaceModularity.AbelianVarietyProjective
attribute [local instance] MvPolynomial.gradedAlgebra

abbrev PP (R : Type) [CommRing R] (n : ℕ) : Scheme.{0} := Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
abbrev sp (R K : Type) [CommRing R] [CommRing K] [Algebra R K] : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R K))

theorem qp {R B : Type} [CommRing R] [CommRing B] {X : Scheme.{0}} {n : ℕ} (φ : X ⟶ PP R n) [IsAffineHom φ]
    (f : X ⟶ Spec (.of B)) [LocallyOfFiniteType f] :
    ∃ (m : ℕ) (i : X ⟶ PP B m), IsImmersion i ∧ i ≫ ProjSpace.π B m = f := by
  obtain ⟨v, h0, h1, h2, h3⟩ := Proj.exists_cocycle_basicOpen_eq_inf_of_mem_of_pos _ one_pos _ (ProjSpace.X_mem_one R n)
  obtain ⟨k1, k2, k3⟩ := Scheme.Hom.app_cocycle_and_basicOpen_app_eq_inf_of_basicOpen_eq_inf φ _ v h1 h2 h3
  exact Scheme.exists_isImmersion_proj_of_affineCover_cocycle_basicOpen_eq_of_locallyOfFiniteType B X f _ _
    (fun i => (h0 i).preimage φ) (by
      rw [← Scheme.Hom.preimage_iSup, Proj.iSup_basicOpen_eq_top _ _ (ProjSpace.irrelevant_le_span_X R n),
        Scheme.Hom.preimage_top]) _ k1 k2 k3

theorem fpqc (k K : Type) [Field k] [Field K] [Algebra k K] :
    (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme) (sp k K) :=
  have hb := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap k K))).2
    ((RingHom.faithfullyFlat_algebraMap_iff).2 inferInstance)
  ⟨⟨hb.2, hb.1⟩, inferInstance⟩

theorem fpqc' {k K : Type} [Field k] [Field K] [Algebra k K] {X Y : Scheme.{0}} {q : X ⟶ Y} {a : X ⟶ _} {b : Y ⟶ _}
    (h : IsPullback q a b (sp k K)) : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme) q :=
  ⟨⟨MorphismProperty.of_isPullback h.flip (fpqc k K).1.1, MorphismProperty.of_isPullback h.flip (fpqc k K).1.2⟩,
    MorphismProperty.of_isPullback h.flip (fpqc k K).2⟩

variable (k K : Type) [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K]

theorem gal : Function.Bijective fun x : K ⊗[k] K => fun σ : K ≃ₐ[k] K =>
    Algebra.TensorProduct.lmul' (S := K) k (Algebra.TensorProduct.map (AlgHom.id k K)
      ((MonoidHom.id _ σ : K ≃ₐ[k] K) : K →ₐ[k] K) x) := by
  let Φ : K ⊗[k] K →ₗ[K] (K ≃ₐ[k] K) → K := LinearMap.pi fun σ =>
    (Algebra.TensorProduct.lift (AlgHom.id K K) (σ : K →ₐ[k] K) fun _ _ => .all _ _).toLinearMap
  have hs : Function.Surjective Φ := by
    have li : LinearIndependent K fun σ : K ≃ₐ[k] K => (σ : K → K) :=
      (linearIndependent_monoidHom K K).comp (fun σ : K ≃ₐ[k] K => (σ : K →* K))
        fun a b h => AlgEquiv.ext fun x => DFunLike.congr_fun h x
    rw [← LinearMap.range_eq_top, eq_top_iff, ← span_flip_eq_top_iff_linearIndependent.2 li, Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    exact ⟨1 ⊗ₜ b, by ext σ; simp [Φ, flip]⟩
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Φ) (by
    simp [IsGalois.card_aut_eq_finrank, ← Nat.card_eq_fintype_card])).2 hs
  refine (congrArg Function.Bijective (?_ : ⇑Φ = _)).mp ⟨hi, hs⟩
  ext x σ
  induction x with
  | zero => simp
  | tmul a b => simp [Φ]
  | add x y hx hy => simp only [map_add, ← hx, ← hy, Pi.add_apply]

variable {k K}
abbrev sg (σ : K ≃ₐ[k] K) := Spec.map (CommRingCat.ofHom (σ : K →+* K))
omit [FiniteDimensional k K] [IsGalois k K] in
theorem specAut_comp_structureMap (σ : K ≃ₐ[k] K) : sg σ ≫ sp k K = sp k K := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; ext x; simp
omit [FiniteDimensional k K] [IsGalois k K] in
theorem galoisConj_hom_mul (σ τ : K ≃ₐ[k] K) : sg (σ * τ) = sg σ ≫ sg τ := by
  rw [← Spec.map_comp]; rfl
omit [FiniteDimensional k K] [IsGalois k K] in
theorem specAut_one₂ : sg (1 : K ≃ₐ[k] K) = 𝟙 _ := Spec.map_id _

variable {X : Scheme.{0}} (f : X ⟶ Spec (.of k))
def tw (σ : K ≃ₐ[k] K) : pullback f (sp k K) ⟶ pullback f (sp k K) :=
  pullback.map _ _ _ _ (𝟙 X) (sg σ) (𝟙 _) (by simp) (by rw [Category.comp_id, specAut_comp_structureMap])
omit [FiniteDimensional k K] [IsGalois k K] in
theorem tw_mul (σ τ : K ≃ₐ[k] K) : tw f (σ * τ) = tw f σ ≫ tw f τ := by
  apply pullback.hom_ext <;> simp [tw, pullback.map, galoisConj_hom_mul, pullback.lift_fst, pullback.lift_snd, pullback.lift_snd_assoc]
omit [FiniteDimensional k K] [IsGalois k K] in
theorem tw_one : tw f (1 : K ≃ₐ[k] K) = 𝟙 _ := by
  apply pullback.hom_ext <;> simp [tw, pullback.map, specAut_one₂]

theorem desc [IsProper f] [LocallyOfFinitePresentation f] {R : Type} [CommRing R] {n : ℕ}
    (φ : pullback f (sp k K) ⟶ PP R n) [IsAffineHom φ] : ∃ (m : ℕ) (i : X ⟶ PP k m), IsClosedImmersion i := by
  obtain ⟨M, p, q, h1, h2, h3, -, h4, -, m, i, hi, rfl⟩ :=
    Scheme.exists_quotient_isPullback_of_galois_of_finite_action k K (K ≃ₐ[k] K) (MonoidHom.id _) (gal k K) _
      (pullback.snd f (sp k K)) inferInstance inferInstance inferInstance
      (exists_isAffineOpen_forall_mem_of_isAffineHom_proj _ φ) (qp φ _)
      (fun σ => ⟨tw f σ, tw f σ⁻¹, by rw [← tw_mul, mul_inv_cancel, tw_one], by rw [← tw_mul, inv_mul_cancel, tw_one]⟩)
      (tw_one f) (tw_mul f) (fun σ => pullback.lift_snd _ _ _)
  obtain ⟨g, hg, e, -⟩ := exists_unique_eq_pullback_map_of_forall_galois_twist_comp_eq_of_finiteDimensional k K X M f _
    h2.isoPullback.hom h2.isoPullback_hom_snd (fun σ _ => by
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.lift_fst, Category.comp_id, IsPullback.isoPullback_hom_fst]
        exact h1 σ
      · simp [pullback.map, pullback.lift_snd])
  have e' : q = pullback.fst f (sp k K) ≫ g := by
    rw [← h2.isoPullback_hom_fst, e]; exact pullback.lift_fst _ _ _
  have sq : IsPullback (pullback.fst f (sp k K)) (𝟙 _) g q := by
    refine IsPullback.of_bot ?_ (by simp [e']) h2
    rw [Category.id_comp, hg]; exact IsPullback.of_hasPullback _ _
  have : IsIso g := MorphismProperty.of_isPullback_of_descendsAlong (P := .isomorphisms _) sq.flip
    (fpqc' h2) (.infer_property _)
  have : IsProper (g ≫ i) := have : IsProper ((g ≫ i) ≫ ProjSpace.π k m) := by rwa [Category.assoc, hg]
    .of_comp _ (ProjSpace.π k m)
  exact ⟨m, g ≫ i, .of_isPreimmersion _ (g ≫ i).isClosedMap.isClosed_range⟩

end AbelianSurfaceModularity.AbelianVarietyProjective
end
end
section
open CategoryTheory Limits AlgebraicGeometry GoodReductionJacobian
noncomputable section
namespace AbelianSurfaceModularity
namespace AbelianVarietyProjective
attribute [local instance] MvPolynomial.gradedAlgebra

theorem sq {X S T U : Scheme.{0}} (f : X ⟶ S) {a : U ⟶ T} {b : T ⟶ S} {c : U ⟶ S} (h : a ≫ b = c) :
    IsPullback (pullback.map f c f b (𝟙 X) a (𝟙 _) (by simp) (by simp [h])) (pullback.snd f c) (pullback.snd f b) a :=
  IsPullback.of_right (by rw [pullback.lift_fst, Category.comp_id, h]; exact .of_hasPullback _ _)
    (pullback.lift_snd _ _ _) (.of_hasPullback f b)

theorem main {k : Type} [Field k] [PerfectField k] {X : Scheme.{0}} {f : X ⟶ Spec (.of k)}
    (hA : AbelianSchemePropertyBundle k f) : ∃ (m : ℕ) (i : X ⟶ PP k m), IsClosedImmersion i := by
  have := hA.smooth
  have := hA.proper
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  let Q := AlgebraicClosure k
  obtain ⟨_, -, n, P, hP⟩ := (hA.baseChange_of_field (sp k Q)).exists_isInvertible_finiteBySections
  let e := (ProjSpace.isPullback_map k Q n).isoPullback
  obtain ⟨L, _, g, h, hg, hf⟩ := exists_intermediateField_finiteDimensional_comp_pullback_map_eq_of_isAlgebraic k Q
    X _ f (ProjSpace.π k n) (P.toProj ≫ e.hom) (by rw [Category.assoc, IsPullback.isoPullback_hom_snd, P.toProj_π])
  have s := IsPullback.of_bot (by
    rw [hg, Category.assoc, IsPullback.isoPullback_hom_snd, P.toProj_π]; exact sq f h) hf.symm (sq (ProjSpace.π k n) h)
  have := IsAffineHom.descendsAlong_surjective_inf_flat_inf_quasiCompact.{0}
  have : IsAffineHom g := MorphismProperty.of_isPullback_of_descendsAlong (P := @IsAffineHom) s.flip
    (fpqc' (sq (ProjSpace.π k n) h)) inferInstance
  let K := IntermediateField.normalClosure k L Q
  have : IsGalois k K := {}
  have h' : sp L K ≫ sp k L = sp k K := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  obtain ⟨m, hm⟩ : ∃ m : pullback f (sp k K) ⟶ pullback f (sp k L), IsAffineHom m :=
    ⟨_, MorphismProperty.of_isPullback (sq f h').flip inferInstance⟩
  have : IsAffineHom (pullback.fst (ProjSpace.π k n) (sp k L)) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip inferInstance
  exact desc (K := K) f (m ≫ g ≫ pullback.fst _ _)

end AbelianVarietyProjective

theorem proj (A : Over (Spec (.of ℚ))) [GrpObj A] (hs : SmoothOfRelativeDimension 2 A.hom)
    (hc : GeometricallyConnected A.hom) (hp : IsProper A.hom) : IsAbelianSurface A := by
  refine ⟨hs, hc, AbelianVarietyProjective.main (f := A.hom) ⟨SmoothOfRelativeDimension.smooth 2 A.hom, hp, fun s => ?_, ?_⟩⟩
  · have := hc.geometrically_connectedSpace (𝟙 _) (𝟙 _) A.hom (IsPullback.id_horiz A.hom)
    rw [show A.hom.base ⁻¹' {s} = Set.univ from Set.eq_univ_of_forall fun x => Subsingleton.elim _ _]
    exact isConnected_univ
  · let : GrpObj (Over.mk A.hom) := ‹GrpObj A›
    exact ⟨relativeGroupLawOfGrpObj ℚ A.hom⟩

end AbelianSurfaceModularity
end
end
