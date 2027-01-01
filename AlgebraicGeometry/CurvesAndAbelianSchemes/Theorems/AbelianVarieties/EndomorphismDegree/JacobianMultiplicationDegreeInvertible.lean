import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.JacobianExistenceOfFiniteBySections
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentCohomology.EulerHilbertPolynomial
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmoothRelativeDimension.KrullDimensionUpperBound
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmoothRelativeDimension.KrullDimensionLowerBound
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.BaseChange
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.PullbackTwistPushforwardEquiv
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.EulerCharacteristic.LeadingCoefficientGenericRank
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Homomorphisms.JacobianFiniteOfFiniteKernel
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Homomorphisms.JacobianFiniteEndomorphismFlat
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianEndomorphismDegreeFinrank
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModulePullback.TensorPower
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MultiplicationMap.JacobianUnramifiedOfUnit
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.EndomorphismDegree.JacobianEtaleKernelCardinality
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GeometricProperties.IrreducibleOverAlgClosed
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianPullback
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.GroupLawExistence.JacobianIndependenceOfGeometricFibre
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.SymmetricMultiplicationPullback
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentCohomology.EulerHilbertPolynomialMonoidal
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.EulerCharacteristic.SnapperMultivariatePolynomial
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveEmbeddings.ClosedImmersionTensor
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveEmbeddings.FiniteTensor
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RelativeGroupLaw.JacobianRelativeDimensionOverLocalRing
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_zpow_iso_tensorPow_of_symmetric


universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry"

open scoped CategoryTheory.MonObj

namespace MumfordSymmetricNsmulPullback

end MumfordSymmetricNsmulPullback
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_zpow_iso_tensorPow_of_symmetric.MumfordSymmetricNsmulPullback"

theorem _root_.AlgebraicGeometry.Scheme.Modules.nonempty_pullback_zpow_iso_tensorPow_of_symmetric
    (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k))
    [GrpObj (Over.mk t)] [IsCommMonObj (Over.mk t)]
    (hsm : Smooth t) (hpr : IsProper t) (hgc : GeometricallyConnected t)
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L)
    (hsym : Nonempty ((Scheme.Modules.pullback ((𝟙 (Over.mk t))⁻¹).left).obj L ≅ L)) (n : ℤ) :
    Nonempty ((Scheme.Modules.pullback ((𝟙 (Over.mk t)) ^ n).left).obj L ≅ L.tensorPow (n * n).toNat) :=
  FermatProofs.S_AlgebraicGeometry_Polarisation_nonempty_pullback_schemeNsmul_iso_tensorPow_sq_of_isSymmetric_monoidalV2.SymmetricMultiplicationPullback.main hsm hpr hgc hL hsym n
end S_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_zpow_iso_tensorPow_of_symmetric
end FermatProofs
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_FiniteBySections_tensor


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry Opposite TopologicalSpace"

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

noncomputable section

namespace SegreTensorFiniteness

section Two

variable {R : Type u} [CommRing R] {X : Scheme.{u}} {f : X ⟶ Spec (.of R)}
  {L M : X.Modules} {N N' : ℕ} (𝔓 : L.ProjPresentation f N) (𝔔 : M.ProjPresentation f N')

variable {𝔓 𝔔}

variable (𝔓 𝔔)

theorem isSeparated_of_isFinite (hφ : IsFinite 𝔓.toProj) : IsSeparated f := by
  rw [← 𝔓.toProj_π]
  infer_instance

theorem isAffineOpen_inf (hφ : IsFinite 𝔓.toProj) {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    IsAffineOpen (U ⊓ V) := by
  have := isSeparated_of_isFinite 𝔓 hφ
  have hd : IsAffineHom (pullback.diagonal f) := inferInstance
  exact isAffineHom_diagonal_iff.mp hd ⊤ (isAffineOpen_top _) U le_top V le_top hU hV

open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ClosedImmersionBySections_tensor_of_projPresentation_monoidalV2.SegreClosedImmersion (DD KK PP WW chart chart_segre_le exists_segre iSup_standardOpen_eq_top isAffineOpen_chart isAffineOpen_standardOpen)
open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_FiniteBySections_tensor_of_projPresentation_monoidalV2.SegreFiniteBySections (isProper_of_isFinite)
theorem finiteBySections_tensor (hφ : IsFinite 𝔓.toProj) (hψ : IsFinite 𝔔.toProj) :
    (L ⊗ M).FiniteBySections f := by
  obtain ⟨𝔖, hσ, hW⟩ := exists_segre 𝔓 𝔔
  refine ⟨_, 𝔖, ?_⟩
  rw [IsFinite.iff_isProper_and_isAffineHom]
  constructor
  · have : IsProper (𝔖.toProj ≫ ProjSpace.π R (KK N N')) := by
      rw [𝔖.toProj_π]
      exact isProper_of_isFinite 𝔓 hφ
    exact IsProper.of_comp 𝔖.toProj (ProjSpace.π R (KK N N'))
  · rw [HasAffineProperty.iff_of_iSup_eq_top (P := @IsAffineHom)
      (fun k => (⟨DD R (KK N N') k, isAffineOpen_standardOpen R (KK N N') k⟩ : (PP R (KK N N')).affineOpens))
      (iSup_standardOpen_eq_top (R := R) (N := KK N N'))]
    intro k
    change IsAffineOpen (chart 𝔖 k)
    have heq : chart 𝔖 k = WW 𝔓 𝔔 k := le_antisymm (chart_segre_le 𝔖 hσ hW k) (hW k)
    rw [heq]
    exact isAffineOpen_inf 𝔓 hφ (isAffineOpen_chart 𝔓 hφ _) (isAffineOpen_chart 𝔔 hψ _)

end Two

end SegreTensorFiniteness

end

theorem _root_.AlgebraicGeometry.Scheme.Modules.FiniteBySections.tensor
    {R : Type u} [CommRing R] {X : Scheme.{u}} {f : X ⟶ Spec (.of R)}
    {L M : X.Modules} (hL : L.FiniteBySections f) (hM : M.FiniteBySections f) :
    (L ⊗ M).FiniteBySections f := by
  obtain ⟨N, 𝔓, hφ⟩ := hL
  obtain ⟨N', 𝔔, hψ⟩ := hM
  exact SegreTensorFiniteness.finiteBySections_tensor 𝔓 𝔔 hφ hψ
end S_AlgebraicGeometry_Scheme_Modules_FiniteBySections_tensor
end FermatProofs
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_isInvertible_nonempty_pullback_inv_iso_coeff_pos_forall_eulerChar_tensorPow_eq


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian"

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace SymmetricAmpleBundle

section Inv

variable {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
  (G : RelativeGroupLaw R f)

theorem inv_inv_apply {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t f) :
    G.inv t (G.inv t x) = x := by
  let := G.pointGroup t
  exact inv_inv x

abbrev invMor : A ⟶ A := (G.inv f RelativeGroupLaw.idPoint).1

theorem invMor_over : invMor G ≫ f = f := (G.inv f RelativeGroupLaw.idPoint).2

open FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_smoothOfRelativeDimension_of_smooth_of_isLocalRing.SmoothDimOverLocalRing (inv_natural)
theorem invMor_comp_invMor : invMor G ≫ invMor G = 𝟙 A := by
  have h1 : (GoodReductionJacobian.schemeHomOverComp (invMor G) (invMor_over G)
      (G.inv f RelativeGroupLaw.idPoint)).1 = invMor G ≫ invMor G := rfl
  have h2 : GoodReductionJacobian.schemeHomOverComp (invMor G) (invMor_over G)
      (RelativeGroupLaw.idPoint : SchemeHomOver f f) = G.inv f RelativeGroupLaw.idPoint := by
    apply Subtype.ext
    change invMor G ≫ 𝟙 A = invMor G
    exact Category.comp_id _
  rw [← h1, inv_natural, h2, inv_inv_apply]

scoped instance isIso_invMor : IsIso (invMor G) :=
  ⟨⟨invMor G, invMor_comp_invMor G, invMor_comp_invMor G⟩⟩

end Inv

section Square

variable {K : Type u} [Field K] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)}
  (G : RelativeGroupLaw K f)

theorem isPullback_invMor :
    IsPullback (invMor G) f f (Spec.map (CommRingCat.ofHom (algebraMap K K))) := by
  have hid : Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 _ := by
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id]
    exact Spec.map_id _
  rw [hid]
  exact IsPullback.of_horiz_isIso ⟨by rw [invMor_over, Category.comp_id]⟩

end Square

section Skel

variable {C : Type*} [Category C] [MonoidalCategory C]

omit [MonoidalCategory C] in
theorem cls_congr {X Y : C} (e : X ≅ Y) : toSkeleton X = toSkeleton Y :=
  toSkeleton_eq_toSkeleton_iff.mpr ⟨e⟩

end Skel

section Symm

variable {A : Scheme.{u}} (e : A ⟶ A) (he : e ≫ e = 𝟙 A)

theorem cls_pullback_tensor (X Y : A.Modules) :
    toSkeleton ((Scheme.Modules.pullback e).obj (X ⊗ Y)) =
      toSkeleton ((Scheme.Modules.pullback e).obj X) * toSkeleton ((Scheme.Modules.pullback e).obj Y) := by
  rw [cls_congr (Scheme.Modules.pullbackTensorObjIso e X Y), FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_mul_mul_tensor_iso_monoidalV2.CubeGroupLawReduction.cls_tensor]

include he in

theorem nonempty_pullback_pullback_iso (X : A.Modules) :
    Nonempty ((Scheme.Modules.pullback e).obj ((Scheme.Modules.pullback e).obj X) ≅ X) :=
  ⟨(Scheme.Modules.pullbackComp e e).app X ≪≫ (Scheme.Modules.pullbackCongr he).app X ≪≫
    (Scheme.Modules.pullbackId A).app X⟩

include he in

theorem nonempty_pullback_symm_iso (𝓛₀ : A.Modules) :
    Nonempty ((Scheme.Modules.pullback e).obj (𝓛₀ ⊗ (Scheme.Modules.pullback e).obj 𝓛₀) ≅
      𝓛₀ ⊗ (Scheme.Modules.pullback e).obj 𝓛₀) := by
  obtain ⟨i⟩ := nonempty_pullback_pullback_iso e he 𝓛₀
  apply toSkeleton_eq_toSkeleton_iff.mp
  rw [cls_pullback_tensor, cls_congr i, FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_pullback_mul_mul_tensor_iso_monoidalV2.CubeGroupLawReduction.cls_tensor, mul_comm]

end Symm

theorem _root_.GoodReductionJacobian.RelativeGroupLaw.exists_isInvertible_nonempty_pullback_inv_iso_coeff_pos_forall_eulerChar_tensorPow_eq
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hA : AbelianSchemePropertyBundle K f) (g : ℕ) [SmoothOfRelativeDimension g f]
    (𝒦 : A.OrderedAffineCover) :
    ∃ 𝓛 : A.Modules, Scheme.Modules.IsInvertible 𝓛 ∧
      Nonempty ((Scheme.Modules.pullback (L.inv f RelativeGroupLaw.idPoint).1).obj 𝓛 ≅ 𝓛) ∧
      ∃ q : Polynomial ℚ, 0 < q.coeff g ∧
        ∀ m : ℕ, ((OModulePresheaf.ofModules f (𝓛.tensorPow m)).eulerChar 𝒦 : ℚ) = q.eval (m : ℚ) := by

  have : IsIntegral A := hA.isIntegral_of_field
  have hdim : topologicalKrullDim A = g :=
    le_antisymm (SmoothOfRelativeDimension.topologicalKrullDim_le f g)
      (SmoothOfRelativeDimension.le_topologicalKrullDim f g)

  obtain ⟨𝓛₀, h𝓛₀, N, 𝔓, hfin⟩ := AbelianSchemePropertyBundle.exists_isInvertible_finiteBySections K f hA

  obtain ⟨𝔓', -, -, hsq⟩ :=
    Scheme.Modules.ProjPresentation.exists_baseChange_of_isPullback (isPullback_invMor L) 𝔓
  have hfin' : IsFinite 𝔓'.toProj :=
    MorphismProperty.of_isPullback (P := @IsFinite) hsq hfin
  have hfs' : ((Scheme.Modules.pullback (invMor L)).obj 𝓛₀).FiniteBySections f := ⟨N, 𝔓', hfin'⟩

  refine ⟨𝓛₀ ⊗ (Scheme.Modules.pullback (invMor L)).obj 𝓛₀,
    h𝓛₀.tensor (h𝓛₀.pullback (invMor L)), nonempty_pullback_symm_iso (invMor L) (invMor_comp_invMor L) 𝓛₀, ?_⟩

  exact Scheme.Modules.FiniteBySections.exists_polynomial_coeff_pos_forall_eulerChar_tensorPow_eq f g hdim _
    (h𝓛₀.tensor (h𝓛₀.pullback (invMor L))) (Scheme.Modules.FiniteBySections.tensor ⟨N, 𝔓, hfin⟩ hfs') 𝒦

end SymmetricAmpleBundle
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_isInvertible_nonempty_pullback_inv_iso_coeff_pos_forall_eulerChar_tensorPow_eq.SymmetricAmpleBundle"

end S_GoodReductionJacobian_RelativeGroupLaw_exists_isInvertible_nonempty_pullback_inv_iso_coeff_pos_forall_eulerChar_tensorPow_eq
end FermatProofs
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_endDegree_nsmul_idPoint_eq_pow_of_natCast_ne_zero


noncomputable section

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian"
open TopologicalSpace Opposite

universe u

namespace MultiplicationIsogenyDegree

section V1

open scoped CategoryTheory.MonObj

variable {K : Type u} [Field K] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)}

local infixl:80 " ⊚ " => NeronModelInfra.schemeHomOverComp

section Points

variable (L : RelativeGroupLaw K f)

theorem compT_mul {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of K)} (z : SchemeHomOver t f)
    (β δ : SchemeHomOver f f) :
    z ⊚ (L.mul f β δ) = L.mul t (z ⊚ β) (z ⊚ δ) := by
  have h := L.mul_natural f t z.1 z.2 β δ
  have e : ∀ δ : SchemeHomOver f f, GoodReductionJacobian.schemeHomOverComp z.1 z.2 δ = z ⊚ δ :=
    fun δ => Subtype.ext rfl
  rw [e, e, e] at h
  exact h

theorem compT_one {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of K)} (z : SchemeHomOver t f) :
    z ⊚ (L.one f) = L.one t := by
  have h := L.one_natural f t z.1 z.2
  have e : GoodReductionJacobian.schemeHomOverComp z.1 z.2 (L.one f) = z ⊚ (L.one f) := Subtype.ext rfl
  rw [e] at h
  exact h

theorem pow_eq_nsmul {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x : SchemeHomOver t f) (n : ℕ) :
    letI := L.pointGroup t; x ^ n = L.nsmul t n x := by
  let := L.pointGroup t
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih]; rfl

theorem comp_idPoint {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of K)} (x : SchemeHomOver t f) :
    x ⊚ (RelativeGroupLaw.idPoint (f := f)) = x :=
  Subtype.ext (Category.comp_id _)

theorem isHom_nsmul (hc : L.IsCommutative) (n : ℕ) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K))
    (x y : SchemeHomOver t f) :
    (L.mul t x y) ⊚ (L.nsmul f n RelativeGroupLaw.idPoint) =
      L.mul t (x ⊚ L.nsmul f n RelativeGroupLaw.idPoint) (y ⊚ L.nsmul f n RelativeGroupLaw.idPoint) := by
  induction n with
  | zero =>
      change (L.mul t x y) ⊚ (L.one f) = L.mul t (x ⊚ L.one f) (y ⊚ L.one f)
      rw [compT_one, compT_one, compT_one, L.one_mul]
  | succ n ih =>
      rw [RelativeGroupLaw.nsmul_succ, compT_mul, compT_mul, compT_mul, ih, comp_idPoint, comp_idPoint,
        comp_idPoint]
      let := L.pointCommGroup hc t
      change (x ⊚ L.nsmul f n RelativeGroupLaw.idPoint * (y ⊚ L.nsmul f n RelativeGroupLaw.idPoint)) * (x * y) =
        (x ⊚ L.nsmul f n RelativeGroupLaw.idPoint * x) * (y ⊚ L.nsmul f n RelativeGroupLaw.idPoint * y)
      exact mul_mul_mul_comm _ _ _ _

end Points

theorem isCommMonObj (L : RelativeGroupLaw K f) (hc : L.IsCommutative) :
    letI := L.grpObjOverMk; IsCommMonObj (Over.mk f) :=
  (L.isCommMonObj_grpObjOverMk_iff_mul_comm).mpr (fun t x y => hc t x y)

private theorem _root_.MultiplicationIsogenyDegree.geometricallyConnected [IsAlgClosed K] (hA : AbelianSchemePropertyBundle K f) :
    GeometricallyConnected f := by
  have : IsIntegral A := GoodReductionJacobian.AbelianSchemePropertyBundle.isIntegral_of_field hA
  have : IrreducibleSpace A := inferInstance
  have : GeometricallyIrreducible f := GeometricallyIrreducible.of_irreducibleSpace_of_isAlgClosed f
  exact GeometricallyIrreducible.geometricallyConnected f

p2m_export "MultiplicationIsogenyDegree" "geometricallyConnected"

def unbundleHom (L : RelativeGroupLaw K f) :
    letI := L.grpObjOverMk; letI := L.pointGroup f;
    (Over.mk f ⟶ Over.mk f) →* SchemeHomOver f f :=
  letI := L.grpObjOverMk; letI := L.pointGroup f
  { toFun := overHomToSchemeHomOver
    map_one' := L.overHomToSchemeHomOver_one f
    map_mul' := fun a b => L.overHomToSchemeHomOver_mul f a b }

theorem toOverHom_idPoint : schemeHomOverToOverHom (RelativeGroupLaw.idPoint (f := f)) = 𝟙 (Over.mk f) :=
  Over.OverMorphism.ext (by simp [schemeHomOverToOverHom])

theorem left_one_zpow_natCast (L : RelativeGroupLaw K f) (n : ℕ) :
    letI := L.grpObjOverMk;
    ((𝟙 (Over.mk f)) ^ (n : ℤ)).left = (L.nsmul f n RelativeGroupLaw.idPoint).1 := by
  let := L.grpObjOverMk; let := L.pointGroup f
  rw [zpow_natCast]
  have h := map_pow (unbundleHom L) (𝟙 (Over.mk f)) n
  change overHomToSchemeHomOver ((𝟙 (Over.mk f)) ^ n) = (overHomToSchemeHomOver (𝟙 (Over.mk f))) ^ n at h
  rw [← toOverHom_idPoint, overHomToSchemeHomOver_schemeHomOverToOverHom, pow_eq_nsmul L f] at h
  rw [toOverHom_idPoint] at h
  exact congrArg Subtype.val h

theorem left_one_inv (L : RelativeGroupLaw K f) :
    letI := L.grpObjOverMk;
    ((𝟙 (Over.mk f))⁻¹).left = (L.inv f RelativeGroupLaw.idPoint).1 := by
  let := L.grpObjOverMk
  have h := L.overHomToSchemeHomOver_inv f (𝟙 (Over.mk f))
  rw [← toOverHom_idPoint, overHomToSchemeHomOver_schemeHomOverToOverHom] at h
  rw [toOverHom_idPoint] at h
  exact congrArg Subtype.val h

theorem exists_orderedAffineCover (hf : IsProper f) : Nonempty A.OrderedAffineCover := by
  have : QuasiCompact f := inferInstance
  have : CompactSpace (Spec (CommRingCat.of K)) := inferInstanceAs (CompactSpace (PrimeSpectrum K))
  have : CompactSpace A := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun V : A.affineOpens => ((V : A.Opens) : Set A))
    (fun V => (V : A.Opens).isOpen) (by
      intro x _
      have hx : x ∈ ((⊤ : A.Opens) : Set A) := trivial
      rw [← iSup_affineOpens_eq_top A, TopologicalSpace.Opens.coe_iSup] at hx
      exact hx)
  let : LinearOrder (s : Set A.affineOpens) :=
    LinearOrder.lift' (fun i => Fintype.equivFin (s : Set A.affineOpens) i) (Equiv.injective _)
  refine ⟨⟨(s : Set A.affineOpens), fun i => (i.1 : A.Opens), fun i => i.1.2, ?_⟩⟩
  apply le_antisymm le_top
  intro x _
  have hx := hs (Set.mem_univ x)
  rw [TopologicalSpace.Opens.mem_iSup]
  simp only [Set.mem_iUnion] at hx
  obtain ⟨V, hV, hxV⟩ := hx
  exact ⟨⟨V, hV⟩, hxV⟩

theorem eulerChar_congr {M M' : A.Modules} (e : M ≅ M') (𝒦 : A.OrderedAffineCover) :
    (OModulePresheaf.ofModules f M).eulerChar 𝒦 = (OModulePresheaf.ofModules f M').eulerChar 𝒦 :=
  _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_FiniteBySections_exists_polynomial_coeff_pos_forall_eulerChar_tensorPow_eq_monoidalV2.EulerCharPolynomialPositive.eulerChar_congr f e 𝒦

section Alg

p2m_open "Polynomial AlgebraicGeometry.Polynomial"

def dil (q : ℚ[X]) (c : ℚ) : ℚ[X] := q.sum fun i a => C (a * c ^ i) * X ^ i

theorem dil_eval (q : ℚ[X]) (c m : ℚ) : (dil q c).eval m = q.eval (c * m) := by
  rw [dil, Polynomial.sum, eval_finsetSum, eval_eq_sum, Polynomial.sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [eval_mul, eval_C, eval_pow, eval_X, mul_pow]
  ring

theorem dil_coeff (q : ℚ[X]) (c : ℚ) (g : ℕ) : (dil q c).coeff g = c ^ g * q.coeff g := by
  rw [dil, Polynomial.sum, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · ring
  · rw [mem_support_iff, not_not] at h
    rw [h, mul_zero]

end Alg

end V1

namespace Isog

open AlgebraicGeometry.OModulePresheaf

section Chi

variable {R : Type u} [CommRing R]

theorem eulerChar_eq_of_equiv {V V' : Scheme.{u}} {π : V ⟶ Spec (.of R)} {π' : V' ⟶ Spec (.of R)}
    (F : OModulePresheaf π) (F' : OModulePresheaf π') (K : V.OrderedAffineCover) (K' : V'.OrderedAffineCover)
    (hcard : Fintype.card K.ι = Fintype.card K'.ι)
    (h0 : Nonempty (F.H0 K ≃ₗ[R] F'.H0 K')) (hs : ∀ i : ℕ, Nonempty (F.HSucc K i ≃ₗ[R] F'.HSucc K' i)) :
    F.eulerChar K = F'.eulerChar K' := by
  have h : ∀ i, F.cechFinrank K i = F'.cechFinrank K' i := by
    intro i
    cases i with
    | zero => obtain ⟨e⟩ := h0; exact e.finrank_eq
    | succ j => obtain ⟨e⟩ := hs j; exact e.finrank_eq
  rw [eulerChar_def, eulerChar_def, hcard]
  exact Finset.sum_congr rfl fun i _ => by rw [h i]

theorem eulerChar_ofModules_congr {V : Scheme.{u}} {π π' : V ⟶ Spec (.of R)} (h : π = π') (X : V.Modules)
    (K : V.OrderedAffineCover) : (ofModules π X).eulerChar K = (ofModules π' X).eulerChar K := by
  subst h; rfl

end Chi

section PushUnit

variable {R : Type u} [CommRing R] {V Z : Scheme.{u}} (π : V ⟶ Spec (.of R)) (ι : Z ⟶ V)

theorem preimage_eq_bot (U : V.Opens) (hU : (U : Set V) = ∅) : ι ⁻¹ᵁ U = ⊥ := by
  ext z
  simp only [Opens.map_coe, Set.mem_preimage, SetLike.mem_coe, Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
  intro hz
  have : ι.base z ∈ (U : Set V) := hz
  rw [hU] at this
  exact this

open FermatProofs.S_AlgebraicGeometry_Scheme_Hom_isInvertible_ker_of_comp_eq_id.GraphLocalEquation (subsingleton_sections_bot)
theorem supportedIn_top : (pushforwardUnit π ι).SupportedIn ⊤ := fun U hU =>
  subsingleton_sections_bot _ (preimage_eq_bot ι U.1 (by simpa [Closeds.coe_top, Set.inter_univ] using hU))

open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_isCoherent_isQuasicoherent_supportedIn_pushforwardUnit.PushforwardUnitCoherent (appLE_rfl_apply)
theorem isCoherent [IsFinite ι] : (pushforwardUnit π ι).IsCoherent := by
  intro U
  have hfin : (ι.app U.1).hom.Finite := IsFinite.finite_app ι U.1 U.2
  have heq : ι.appLE U.1 (ι ⁻¹ᵁ U.1) le_rfl = ι.app U.1 := by
    ext a; exact appLE_rfl_apply ι U.1 a
  let : Algebra Γ(V, U.1) Γ(Z, ι ⁻¹ᵁ U.1) := (ι.appLE U.1 (ι ⁻¹ᵁ U.1) le_rfl).hom.toAlgebra
  have hfin' : Module.Finite Γ(V, U.1) Γ(Z, ι ⁻¹ᵁ U.1) := by
    have : (ι.appLE U.1 (ι ⁻¹ᵁ U.1) le_rfl).hom.Finite := by rw [heq]; exact hfin
    exact this
  exact hfin'

theorem loc_core [IsAffineHom ι] (U : V.affineOpens) (g : Γ(Z, ι ⁻¹ᵁ U.1)) (W' : Z.Opens) (hle : W' ≤ ι ⁻¹ᵁ U.1)
    (hW' : W' = Z.basicOpen g) :
    (∀ x : Γ(Z, W'), ∃ (n : ℕ) (y : Γ(Z, ι ⁻¹ᵁ U.1)),
        Z.presheaf.map (homOfLE hle).op y = Z.presheaf.map (homOfLE hle).op (g ^ n) * x) ∧
      (∀ y : Γ(Z, ι ⁻¹ᵁ U.1), Z.presheaf.map (homOfLE hle).op y = 0 → ∃ n : ℕ, g ^ n * y = 0) := by
  subst hW'
  have hW : IsAffineOpen (ι ⁻¹ᵁ U.1) := U.2.preimage ι
  have : IsLocalization.Away g Γ(Z, Z.basicOpen g) := hW.isLocalization_basicOpen g
  have halg : ∀ y : Γ(Z, ι ⁻¹ᵁ U.1),
      algebraMap Γ(Z, ι ⁻¹ᵁ U.1) Γ(Z, Z.basicOpen g) y = Z.presheaf.map (homOfLE hle).op y := fun y => by
    rw [Subsingleton.elim (homOfLE hle) (homOfLE (Z.basicOpen_le g))]; rfl
  constructor
  · intro x
    obtain ⟨⟨y, ⟨_, n, rfl⟩⟩, h⟩ := IsLocalization.surj (Submonoid.powers g) x
    refine ⟨n, y, ?_⟩
    rw [← halg, ← halg, ← h, mul_comm]
  · intro y hy
    rw [← halg] at hy
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers g) _ _).mp hy
    exact ⟨n, hn⟩

open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_isCoherent_isQuasicoherent_supportedIn_pushforwardUnit.PushforwardUnitCoherent (pre_le preimage_basicOpen_eq res_eq smul_basicOpen smul_top)
theorem isQuasicoherent [IsAffineHom ι] : (pushforwardUnit π ι).IsQuasicoherent := by
  intro U f
  set g : Γ(Z, ι ⁻¹ᵁ U.1) := ι.appLE U.1 (ι ⁻¹ᵁ U.1) le_rfl f with hg
  obtain ⟨h1, h2⟩ := loc_core ι U g (ι ⁻¹ᵁ V.basicOpen f) (pre_le ι U f) (preimage_basicOpen_eq ι U f)
  constructor
  · intro x
    obtain ⟨n, y, hy⟩ := h1 x
    refine ⟨n, y, ?_⟩
    rw [res_eq, smul_basicOpen]
    show Z.presheaf.map (homOfLE (pre_le ι U f)).op y =
      Z.presheaf.map (homOfLE (pre_le ι U f)).op (ι.appLE U.1 (ι ⁻¹ᵁ U.1) le_rfl (f ^ n)) *
        (show Γ(Z, ι ⁻¹ᵁ V.basicOpen f) from x)
    rw [map_pow (ι.appLE U.1 (ι ⁻¹ᵁ U.1) le_rfl).hom]
    exact hy
  · intro y hy
    rw [res_eq] at hy
    obtain ⟨n, hn⟩ := h2 y hy
    refine ⟨n, ?_⟩
    rw [smul_top]
    show ι.appLE U.1 (ι ⁻¹ᵁ U.1) le_rfl (f ^ n) * (show Γ(Z, ι ⁻¹ᵁ U.1) from y) = 0
    rw [map_pow (ι.appLE U.1 (ι ⁻¹ᵁ U.1) le_rfl).hom]
    exact hn

end PushUnit

section Rank

variable {R : Type u} [CommRing R] {V Z : Scheme.{u}} (π : V ⟶ Spec (.of R)) (ι : Z ⟶ V)

theorem finrank_comp_iso {X Y Y' : Scheme.{u}} (g : X ⟶ Y) [Flat g] [IsFinite g] (e : Y ≅ Y') (z : Y') :
    Scheme.Hom.finrank (g ≫ e.hom) z = Scheme.Hom.finrank g (e.inv.base z) := by
  have sq : IsPullback (𝟙 X) (g ≫ e.hom) g e.inv := IsPullback.of_horiz_isIso ⟨by simp⟩
  exact Scheme.Hom.finrank_of_isPullback _ _ _ _ sq z

theorem rankAtStalk_pushforwardUnit_obj [IsFinite ι] [Flat ι] (U : V.affineOpens) (r : ℕ)
    (hr : ∀ y : V, Scheme.Hom.finrank ι y = r) (𝔭 : PrimeSpectrum Γ(V, U.1)) :
    Module.rankAtStalk (R := Γ(V, U.1)) ((pushforwardUnit π ι).obj U.1) 𝔭 = r := by
  have heq : ι.appLE U.1 (ι ⁻¹ᵁ U.1) le_rfl = ι.app U.1 := Scheme.Hom.appLE_eq_app ι
  let alg : Algebra Γ(V, U.1) Γ(Z, ι ⁻¹ᵁ U.1) := (ι.appLE U.1 (ι ⁻¹ᵁ U.1) le_rfl).hom.toAlgebra
  have : Module.Finite Γ(V, U.1) Γ(Z, ι ⁻¹ᵁ U.1) := by
    have : (ι.appLE U.1 (ι ⁻¹ᵁ U.1) le_rfl).hom.Finite := by rw [heq]; exact IsFinite.finite_app ι U.1 U.2
    exact this
  have : Module.Flat Γ(V, U.1) Γ(Z, ι ⁻¹ᵁ U.1) := by
    have : (ι.appLE U.1 (ι ⁻¹ᵁ U.1) le_rfl).hom.Flat :=
      HasRingHomProperty.appLE (P := @Flat) (f := ι) inferInstance U ⟨ι ⁻¹ᵁ U.1, U.2.preimage ι⟩ le_rfl
    exact this
  have key := Scheme.Hom.finrank_SpecMap_algebraMap Γ(V, U.1) Γ(Z, ι ⁻¹ᵁ U.1) 𝔭
  have hmap : CommRingCat.ofHom (algebraMap Γ(V, U.1) Γ(Z, ι ⁻¹ᵁ U.1)) = ι.app U.1 := by
    rw [← heq]; rfl
  rw [hmap] at key

  have hU : IsAffineOpen U.1 := U.2
  have hW : IsAffineOpen (ι ⁻¹ᵁ U.1) := U.2.preimage ι
  have hnat : Spec.map (ι.app U.1) = hW.isoSpec.inv ≫ ((ι ∣_ U.1) ≫ hU.isoSpec.hom) := by
    rw [IsAffineOpen.isoSpec_hom, ← Scheme.Opens.toSpecΓ_naturality, ← Category.assoc,
      IsAffineOpen.isoSpec_inv_toSpecΓ, Category.id_comp]
  have hfr : Scheme.Hom.finrank (Spec.map (ι.app U.1)) 𝔭 = r := by
    rw [hnat, Scheme.Hom.finrank_comp_left_of_isIso, finrank_comp_iso,
      Scheme.Hom.finrank_of_isPullback _ _ _ _ (isPullback_morphismRestrict ι U.1).flip]
    exact hr _
  rw [hfr] at key
  exact key.symm

end Rank

section Setup

variable {K : Type u} [Field K] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)}

theorem krullDim_top_le (g : ℕ) [SmoothOfRelativeDimension g f] :
    topologicalKrullDim ((⊤ : Closeds A) : Set A) ≤ g :=
  (Topology.IsInducing.topologicalKrullDim_le (Topology.IsEmbedding.subtypeVal.isInducing)).trans
    (SmoothOfRelativeDimension.topologicalKrullDim_le f g)

theorem exists_chart_prime [IsIntegral A] [Nonempty A] (𝒦 : A.OrderedAffineCover) :
    ∃ (U₀ : A.affineOpens) (𝔭 : PrimeSpectrum Γ(A, U₀.1)), (∃ i, U₀.1 = 𝒦.U i) ∧ 𝔭.asIdeal = ⊥ := by
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  have ha : a ∈ (⊤ : A.Opens) := trivial
  rw [← 𝒦.iSup_eq_top, Opens.mem_iSup] at ha
  obtain ⟨i, hi⟩ := ha
  have : Nonempty (𝒦.U i) := ⟨⟨a, hi⟩⟩
  exact ⟨⟨𝒦.U i, 𝒦.isAffineOpen i⟩, ⟨⊥, Ideal.isPrime_bot⟩, ⟨i, rfl⟩, rfl⟩

end Setup

section Chain

variable {K : Type u} [Field K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))

variable [IsSeparated f] (𝒦 : A.OrderedAffineCover) (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
  (γ : SchemeHomOver f f) [IsAffineHom γ.1]

include h𝓛 in

theorem eulerChar_twist_eq (m : ℕ) :
    ((pushforwardUnit f γ.1).twist (𝓛.tensorPow m)).eulerChar 𝒦 =
      (ofModules f (((Scheme.Modules.pullback γ.1).obj 𝓛).tensorPow m)).eulerChar 𝒦 := by
  have hN : Scheme.Modules.IsInvertible (𝓛.tensorPow m) := AlgebraicGeometry.Scheme.Modules.IsInvertible.tensorPow h𝓛 m

  have e1 : ((pushforwardUnit f γ.1).twist (𝓛.tensorPow m)).eulerChar 𝒦 =
      (ofModules (γ.1 ≫ f) ((Scheme.Modules.pullback γ.1).obj (𝓛.tensorPow m))).eulerChar (𝒦.comap γ.1) := by
    obtain ⟨h0, hs⟩ := nonempty_cechEquiv_ofModules_pullback_comap_twist_pushforwardUnit f γ.1 𝒦 (𝓛.tensorPow m) hN.1
    exact (eulerChar_eq_of_equiv (ofModules (γ.1 ≫ f) ((Scheme.Modules.pullback γ.1).obj (𝓛.tensorPow m)))
      ((pushforwardUnit f γ.1).twist (𝓛.tensorPow m)) (𝒦.comap γ.1) 𝒦 rfl h0 hs).symm

  have e2 := eulerChar_ofModules_congr γ.2 ((Scheme.Modules.pullback γ.1).obj (𝓛.tensorPow m)) (𝒦.comap γ.1)

  have hq : (ofModules f ((Scheme.Modules.pullback γ.1).obj (𝓛.tensorPow m))).IsQuasicoherent :=
    isQuasicoherent_ofModules_of_locallyTrivial f _ (hN.pullback γ.1).1
  have e3 : (ofModules f ((Scheme.Modules.pullback γ.1).obj (𝓛.tensorPow m))).eulerChar (𝒦.comap γ.1) =
      (ofModules f ((Scheme.Modules.pullback γ.1).obj (𝓛.tensorPow m))).eulerChar 𝒦 := by
    obtain ⟨h0, hs⟩ := nonempty_cechEquiv_ofModules_of_isQuasicoherent_of_isSeparated f
      ((Scheme.Modules.pullback γ.1).obj (𝓛.tensorPow m)) hq (𝒦.comap γ.1) 𝒦
    exact eulerChar_eq_of_equiv (ofModules f ((Scheme.Modules.pullback γ.1).obj (𝓛.tensorPow m)))
      (ofModules f ((Scheme.Modules.pullback γ.1).obj (𝓛.tensorPow m))) (𝒦.comap γ.1) 𝒦 rfl h0 hs

  have e4 : (ofModules f ((Scheme.Modules.pullback γ.1).obj (𝓛.tensorPow m))).eulerChar 𝒦 =
      (ofModules f (((Scheme.Modules.pullback γ.1).obj 𝓛).tensorPow m)).eulerChar 𝒦 := by
    obtain ⟨e⟩ := Scheme.Modules.nonempty_pullback_tensorPow_iso γ.1 𝓛 m
    obtain ⟨h0, hs, -⟩ := nonempty_cechEquiv_ofModules_of_iso f e 𝒦
    exact eulerChar_eq_of_equiv (ofModules f ((Scheme.Modules.pullback γ.1).obj (𝓛.tensorPow m)))
      (ofModules f (((Scheme.Modules.pullback γ.1).obj 𝓛).tensorPow m)) 𝒦 𝒦 rfl h0 hs
  rw [e1, e2, e3, e4]

end Chain

section ProjIsog

variable (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
  (L : RelativeGroupLaw K f) (hA : AbelianSchemePropertyBundle K f)
  (g : ℕ) [SmoothOfRelativeDimension g f]
  (𝒦 : A.OrderedAffineCover) (𝓛 : A.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
  (γ : SchemeHomOver f f)
  (hγ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t f),
    NeronModelInfra.schemeHomOverComp (L.mul t x y) γ =
      L.mul t (NeronModelInfra.schemeHomOverComp x γ) (NeronModelInfra.schemeHomOverComp y γ))
  (hfin : IsFinite (L.endKerStr γ))
  (p q : Polynomial ℚ)
  (hp : ∀ m : ℕ, ((OModulePresheaf.ofModules f
      (((Scheme.Modules.pullback γ.1).obj 𝓛).tensorPow m)).eulerChar 𝒦 : ℚ) = p.eval (m : ℚ))
  (hq : ∀ m : ℕ, ((OModulePresheaf.ofModules f (𝓛.tensorPow m)).eulerChar 𝒦 : ℚ) = q.eval (m : ℚ))

open FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_of_isPullback.AbelianSchemeBaseChange (connectedSpace_of_field)
include hA hγ hfin hp hq h𝓛 in

theorem coeff_eq_endDegree_mul_coeff : p.coeff g = (L.endDegree γ : ℚ) * q.coeff g := by
  classical
  have := hA.proper
  have := hA.smooth
  have : ConnectedSpace A := connectedSpace_of_field hA
  have : IsIntegral A := AbelianSchemePropertyBundle.isIntegral_of_field hA

  have := hfin
  have : IsFinite γ.1 := RelativeGroupLaw.isFinite_of_isFinite_endKerStr K f L γ hγ
  have : Flat γ.1 := AbelianSchemePropertyBundle.flat_of_isFinite K hA γ
  obtain ⟨-, -, hrank⟩ := RelativeGroupLaw.surjective_and_endDegree_eq_finrank_of_isFinite_of_flat K f L γ

  set G : OModulePresheaf f := pushforwardUnit f γ.1 with hG
  have hGc : G.IsCoherent := isCoherent f γ.1
  have hGq : G.IsQuasicoherent := isQuasicoherent f γ.1
  have hGs : G.SupportedIn ⊤ := supportedIn_top f γ.1

  obtain ⟨p', -, hp'⟩ := exists_polynomial_forall_eulerChar_twist_tensorPow_eq f 𝒦 G hGc hGq ⊤ hGs g
    (krullDim_top_le (f := f) g) 𝓛 h𝓛.1

  have hpp : p' = p := by
    refine Polynomial.eq_of_infinite_eval_eq p' p
      ((Set.infinite_range_of_injective Nat.cast_injective).mono ?_)
    rintro _ ⟨m, rfl⟩
    show p'.eval (m : ℚ) = p.eval (m : ℚ)
    rw [← hp' m, ← hp m, hG, eulerChar_twist_eq f 𝒦 𝓛 h𝓛 γ m]

  obtain ⟨U₀, 𝔭, -, h𝔭⟩ := exists_chart_prime (A := A) 𝒦
  have hlead := coeff_eq_rankAtStalk_mul_coeff_of_forall_eulerChar_twist_tensorPow_eq f 𝒦 𝓛 h𝓛.1 g
    (SmoothOfRelativeDimension.topologicalKrullDim_le f g) q hq G hGc hGq p' hp' U₀ 𝔭 h𝔭
  have hrk : Module.rankAtStalk (R := Γ(A, U₀.1)) (G.obj U₀.1) 𝔭 = L.endDegree γ :=
    rankAtStalk_pushforwardUnit_obj f γ.1 U₀ (L.endDegree γ) (fun y => (hrank y).symm) 𝔭
  rw [← hpp, hlead, hrk]

end ProjIsog

end Isog

section Tail

open scoped CategoryTheory.MonObj

variable {K : Type u} [Field K] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)}

section EtaleKernel

open FermatProofs.S_GoodReductionJacobian_nonempty_relativeGroupLaw_geometricFibre_of_nonempty_of_ker_eq.GeometricFibreGroupLaw (locallyOfFinitePresentation_of_field)
theorem etale_endKerStr_nsmul (L : RelativeGroupLaw K f) (hc : L.IsCommutative)
    [LocallyOfFiniteType f] (n : ℕ) (hn : (n : K) ≠ 0) :
    Etale (L.endKerStr (L.nsmul f n RelativeGroupLaw.idPoint)) := by
  have hunit : IsUnit (n : K) := isUnit_iff_ne_zero.mpr hn
  have hfu : FormallyUnramified (L.schemeNsmul n) :=
    GoodReductionJacobian.RelativeGroupLaw.formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing
      L (fun t x y => hc t x y) n hunit
  have : FormallyUnramified (L.nsmul f n RelativeGroupLaw.idPoint).1 := hfu
  have : LocallyOfFiniteType ((L.nsmul f n RelativeGroupLaw.idPoint).1 ≫ f) := by
    rw [(L.nsmul f n RelativeGroupLaw.idPoint).2]; infer_instance
  have : LocallyOfFiniteType (L.nsmul f n RelativeGroupLaw.idPoint).1 :=
    locallyOfFiniteType_of_comp _ f
  have : FormallyUnramified (L.endKerStr (L.nsmul f n RelativeGroupLaw.idPoint)) :=
    MorphismProperty.pullback_snd _ _ inferInstance
  have : LocallyOfFiniteType (L.endKerStr (L.nsmul f n RelativeGroupLaw.idPoint)) :=
    MorphismProperty.pullback_snd _ _ inferInstance
  have : LocallyOfFinitePresentation (L.endKerStr (L.nsmul f n RelativeGroupLaw.idPoint)) :=
    locallyOfFinitePresentation_of_field _
  have : Flat (L.endKerStr (L.nsmul f n RelativeGroupLaw.idPoint)) := inferInstance
  exact Etale.of_formallyUnramified_of_flat _

theorem isFinite_endKerStr_nsmul [IsAlgClosed K] (L : RelativeGroupLaw K f) (hc : L.IsCommutative)
    (hA : AbelianSchemePropertyBundle K f) (n : ℕ) (hn : (n : K) ≠ 0) :
    IsFinite (L.endKerStr (L.nsmul f n RelativeGroupLaw.idPoint)) := by
  have : IsProper f := hA.proper
  have : Etale (L.endKerStr (L.nsmul f n RelativeGroupLaw.idPoint)) := etale_endKerStr_nsmul L hc n hn
  exact (GoodReductionJacobian.RelativeGroupLaw.isFinite_endKerStr_and_natCard_eq_endDegree_of_etale
    K f L (L.nsmul f n RelativeGroupLaw.idPoint)).1

end EtaleKernel

section Main

variable [IsAlgClosed K] (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
  (g : ℕ) [SmoothOfRelativeDimension g f]

include hc hA

theorem main (n : ℕ) (hn : (n : K) ≠ 0) : L.endDegree (L.nsmul f n RelativeGroupLaw.idPoint) = n ^ (2 * g) := by

  obtain ⟨𝒦⟩ := exists_orderedAffineCover (f := f) hA.proper
  obtain ⟨𝓛, h𝓛, hsym, q, hq0, hq⟩ :=
    RelativeGroupLaw.exists_isInvertible_nonempty_pullback_inv_iso_coeff_pos_forall_eulerChar_tensorPow_eq
      K f L hA g 𝒦

  let := L.grpObjOverMk
  have := isCommMonObj L hc
  have hsym' : Nonempty ((Scheme.Modules.pullback ((𝟙 (Over.mk f))⁻¹).left).obj 𝓛 ≅ 𝓛) := by
    rw [left_one_inv L]; exact hsym
  set φ : SchemeHomOver f f := L.nsmul f n RelativeGroupLaw.idPoint with hφ
  have hN : Nonempty ((Scheme.Modules.pullback φ.1).obj 𝓛 ≅ 𝓛.tensorPow (n * n)) := by
    have h := Scheme.Modules.nonempty_pullback_zpow_iso_tensorPow_of_symmetric K f hA.smooth hA.proper
      (geometricallyConnected (f := f) hA) 𝓛 h𝓛 hsym' (n : ℤ)
    rw [left_one_zpow_natCast L n, show ((n : ℤ) * (n : ℤ)).toNat = n * n by
      rw [← Nat.cast_mul]; exact Int.toNat_natCast (n * n)] at h
    exact h
  obtain ⟨eN⟩ := hN

  have hcls : ∀ m : ℕ, Nonempty ((((Scheme.Modules.pullback φ.1).obj 𝓛).tensorPow m) ≅ 𝓛.tensorPow (n * n * m)) := by
    intro m
    apply toSkeleton_eq_toSkeleton_iff.mp
    rw [FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_mvPolynomial_totalDegree_le_forall_eulerChar_tensor_eq_monoidalV2.MultivariateSnapper.cls_tensorPow, FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_mvPolynomial_totalDegree_le_forall_eulerChar_tensor_eq_monoidalV2.MultivariateSnapper.cls_tensorPow, toSkeleton_eq_toSkeleton_iff.mpr ⟨eN⟩, FermatProofs.S_AlgebraicGeometry_OModulePresheaf_exists_mvPolynomial_totalDegree_le_forall_eulerChar_tensor_eq_monoidalV2.MultivariateSnapper.cls_tensorPow, ← pow_mul]

  have hp : ∀ m : ℕ, ((OModulePresheaf.ofModules f
      (((Scheme.Modules.pullback φ.1).obj 𝓛).tensorPow m)).eulerChar 𝒦 : ℚ) =
        (dil q ((n : ℚ) * n)).eval (m : ℚ) := by
    intro m
    obtain ⟨e⟩ := hcls m
    rw [eulerChar_congr (f := f) e 𝒦, hq (n * n * m), dil_eval]
    push_cast
    ring_nf

  have hfinKer : IsFinite (L.endKerStr φ) := isFinite_endKerStr_nsmul L hc hA n hn
  have key := Isog.coeff_eq_endDegree_mul_coeff K f L hA g 𝒦 𝓛 h𝓛
    φ (fun {T} t x y => isHom_nsmul L hc n t x y) hfinKer (dil q ((n : ℚ) * n)) q hp hq
  rw [dil_coeff] at key
  have hq0' : q.coeff g ≠ 0 := ne_of_gt hq0
  have h1 : ((L.endDegree φ : ℕ) : ℚ) = ((n : ℚ) * n) ^ g := mul_right_cancel₀ hq0' key.symm
  have h2 : ((L.endDegree φ : ℕ) : ℚ) = ((n ^ (2 * g) : ℕ) : ℚ) := by
    rw [h1]; push_cast; ring
  exact_mod_cast h2

end Main

end Tail

end MultiplicationIsogenyDegree

theorem _root_.GoodReductionJacobian.RelativeGroupLaw.endDegree_nsmul_idPoint_eq_pow_of_natCast_ne_zero
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f] (n : ℕ) (hn : (n : K) ≠ 0) :
    L.endDegree (L.nsmul f n RelativeGroupLaw.idPoint) = n ^ (2 * g) :=
  MultiplicationIsogenyDegree.main L hc hA g n hn

end
end S_GoodReductionJacobian_RelativeGroupLaw_endDegree_nsmul_idPoint_eq_pow_of_natCast_ne_zero
end FermatProofs
