import ForMathlib.Compatibility.ShortNames
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.EulerCharacteristic.TensorPowerPolynomialMonoidal
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.TensorPowerTwist
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.EquivOfIso
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.HomologicalAlgebra.ModuleComplexes.CohomologyOfIsomorphicComplexes
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpace.LineBundleOfMorphism
namespace FermatProofs.S_AlgebraicGeometry_ProjSpace_topologicalKrullDim_le_of_isClosedImmersion


universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace ProjSpaceKrullDimension

open TopologicalSpace Order

theorem topologicalKrullDim_le_of_iSup_eq_top {X : Type u} [TopologicalSpace X] {ι : Type*}
    (U : ι → Opens X) (hU : iSup U = ⊤) (N : WithBot ℕ∞)
    (hN : ∀ i, topologicalKrullDim (U i) ≤ N) : topologicalKrullDim X ≤ N := by
  unfold topologicalKrullDim
  rw [krullDim_eq_iSup_coheight, iSup_le_iff]
  intro Z
  obtain ⟨x, hx⟩ := Z.2.nonempty
  have hxU : x ∈ iSup U := by rw [hU]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hxU
  have hf : Topology.IsOpenEmbedding (Subtype.val : U i → X) := (U i).2.isOpenEmbedding_subtypeVal
  let e := IrreducibleCloseds.orderIsoOfIsOpenEmbedding _ hf
  let Z' : IrreducibleCloseds (U i) := e.symm ⟨Z, ⟨⟨x, hi⟩, hx⟩⟩
  have hZ : IrreducibleCloseds.map Subtype.val hf.continuous Z' = Z :=
    congr_arg Subtype.val (e.apply_symm_apply ⟨Z, ⟨⟨x, hi⟩, hx⟩⟩)
  calc (coheight Z : WithBot ℕ∞) = coheight (IrreducibleCloseds.map Subtype.val hf.continuous Z') := by rw [hZ]
    _ = coheight Z' := by rw [hf.coheight_map]
    _ ≤ krullDim (IrreducibleCloseds (U i)) := coheight_le_krullDim _
    _ ≤ N := hN i

variable (k : Type u) [Field k] (n : ℕ)

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k

theorem ringKrullDim_away_le (i : Fin (n + 1)) :
    ringKrullDim (HomogeneousLocalization.Away 𝒜 (X i)) ≤ n := by
  classical
  let g : MvPolynomial {j : Fin (n + 1) // j ≠ i} k →ₐ[k] HomogeneousLocalization.Away 𝒜 (X i) :=
    MvPolynomial.aeval fun j => ProjSpace.ratio k n i j.1
  have hg : Function.Surjective g := by
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval, eq_top_iff,
      ← ProjSpace.adjoin_range_ratio k n i]
    refine Algebra.adjoin_le ?_
    intro x hx
    obtain ⟨j, rfl⟩ := hx
    by_cases hj : j = i
    · subst hj; rw [ProjSpace.ratio_self k n j]; exact Subalgebra.one_mem _
    · exact Algebra.subset_adjoin ⟨⟨j, hj⟩, rfl⟩
  refine (ringKrullDim_le_of_surjective g.toRingHom hg).trans ?_
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field, zero_add,
    Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  simp

theorem topologicalKrullDim_basicOpen_le (i : Fin (n + 1)) :
    topologicalKrullDim (Proj.basicOpen 𝒜 (X i)) ≤ n := by
  have e := (Proj.basicOpenIsoSpec 𝒜 (X i) (ProjSpace.X_mem_one k n i) one_pos).hom.homeomorph
  change topologicalKrullDim (Proj.basicOpen 𝒜 (X i) : Scheme.{u}) ≤ n
  rw [IsHomeomorph.topologicalKrullDim_eq _ e.isHomeomorph]
  change topologicalKrullDim (PrimeSpectrum (HomogeneousLocalization.Away 𝒜 (X i))) ≤ n
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact ringKrullDim_away_le k n i

theorem iSup_basicOpen_X : (⨆ i : Fin (n + 1), Proj.basicOpen 𝒜 (X i)) = ⊤ := by
  have h1 := (ProjSpace.affineOpenCover k n).openCover.iSup_opensRange
  simp only [ProjSpace.affineOpenCover_f] at h1
  calc (⨆ i : Fin (n + 1), Proj.basicOpen 𝒜 (X i))
      = ⨆ i : Fin (n + 1), (Proj.awayι 𝒜 (X i) (ProjSpace.X_mem_one k n i) one_pos).opensRange :=
        iSup_congr fun i => (Proj.opensRange_awayι _ _ _ _).symm
    _ = ⊤ := h1

theorem topologicalKrullDim_proj_le : topologicalKrullDim (Proj 𝒜) ≤ n :=
  topologicalKrullDim_le_of_iSup_eq_top (fun i : Fin (n + 1) => Proj.basicOpen 𝒜 (X i))
    (iSup_basicOpen_X k n) n (topologicalKrullDim_basicOpen_le k n)

end ProjSpaceKrullDimension

open ProjSpaceKrullDimension in

theorem solution
    {k : Type u} [Field k] {n : ℕ} {Z : Scheme.{u}}
    (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsClosedImmersion ι] :
    topologicalKrullDim Z ≤ n :=
  (Topology.IsInducing.topologicalKrullDim_le ι.isClosedEmbedding.isInducing).trans (topologicalKrullDim_proj_le k n)
end S_AlgebraicGeometry_ProjSpace_topologicalKrullDim_le_of_isClosedImmersion
end FermatProofs
section


universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.ProjSpace.topologicalKrullDim_le_of_isClosedImmersion
    {k : Type u} [Field k] {n : ℕ} {Z : Scheme.{u}}
    (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsClosedImmersion ι] :
    topologicalKrullDim Z ≤ n := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_ProjSpace_topologicalKrullDim_le_of_isClosedImmersion.solution
end
namespace FermatProofs.S_AlgebraicGeometry_ProjSpace_exists_polynomial_natDegree_le_forall_eulerChar_twist_stdCoverPullback_eq


universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial TensorProduct CategoryTheory.MonoidalCategory"

attribute [local instance] MvPolynomial.gradedAlgebra

namespace TwistEulerCharPolynomial

p2m_open "AlgebraicGeometry.OModulePresheaf~twist~tensor~zero"

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}

structure NatFamily (F G : OModulePresheaf π) where
  app : ∀ U : V.Opens, F.obj U →+ G.obj U
  smul : ∀ (U : V.Opens) (r : R) (x : F.obj U), app U (r • x) = r • app U x
  natural : ∀ {U U' : V.Opens} (h : U ≤ U') (x : F.obj U'), app U (F.res h x) = G.res h (app U' x)

variable {F G : OModulePresheaf π} (η : NatFamily F G) (K : V.OrderedAffineCover)

def appₗ (U : V.Opens) : F.obj U →ₗ[R] G.obj U :=
  { toFun := η.app U, map_add' := map_add (η.app U), map_smul' := η.smul U }

def cochainMap (i : ℕ) : F.cochain K i →ₗ[R] G.cochain K i :=
  LinearMap.pi fun s => (appₗ η (K.inter s)).comp (LinearMap.proj s)

theorem cochainMap_apply (i : ℕ) (c : F.cochain K i) (s : K.Idx i) :
    cochainMap η K i c s = η.app (K.inter s) (c s) := rfl

theorem cochainMap_d (i : ℕ) (c : F.cochain K i) :
    cochainMap η K (i + 1) (F.d K i c) = G.d K i (cochainMap η K i c) := by
  funext s
  rw [cochainMap_apply, d_apply, d_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, η.natural, cochainMap_apply]

theorem cochainMap_bijective (hη : ∀ (i : ℕ) (s : K.Idx i), Function.Bijective (η.app (K.inter s))) (i : ℕ) :
    Function.Bijective (cochainMap η K i) := by
  constructor
  · intro c c' h
    funext s
    exact (hη i s).1 (by rw [← cochainMap_apply, ← cochainMap_apply, h])
  · intro c
    refine ⟨fun s => (Equiv.ofBijective _ (hη i s)).symm (c s), funext fun s => ?_⟩
    rw [cochainMap_apply]
    exact Equiv.ofBijective_apply_symm_apply _ (hη i s) (c s)

theorem eulerChar_eq_of_natFamily (hη : ∀ (i : ℕ) (s : K.Idx i), Function.Bijective (η.app (K.inter s))) :
    F.eulerChar K = G.eulerChar K := by
  have hcomm := LinearMap.nonempty_kerModRange_equiv_of_equiv_comm (F.d K) (G.d K)
    (fun i => LinearEquiv.ofBijective (cochainMap η K i) (cochainMap_bijective η K hη i))
    (fun i x => cochainMap_d η K i x)
  rw [eulerChar_def, eulerChar_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  cases i with
  | zero =>
      obtain ⟨e⟩ := hcomm.1
      rw [cechFinrank_zero, cechFinrank_zero]
      exact e.finrank_eq
  | succ i =>
      obtain ⟨e⟩ := hcomm.2 i
      rw [cechFinrank_succ, cechFinrank_succ]
      exact e.finrank_eq

theorem eulerChar_eq_of_nonempty_equiv
    (h0 : Nonempty (F.H0 K ≃ₗ[R] G.H0 K)) (hs : ∀ i : ℕ, Nonempty (F.HSucc K i ≃ₗ[R] G.HSucc K i)) :
    F.eulerChar K = G.eulerChar K := by
  rw [eulerChar_def, eulerChar_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  cases i with
  | zero => obtain ⟨e⟩ := h0; rw [cechFinrank_zero, cechFinrank_zero]; exact e.finrank_eq
  | succ i => obtain ⟨e⟩ := hs i; rw [cechFinrank_succ, cechFinrank_succ]; exact e.finrank_eq

theorem supportedIn_top (M : V.Modules) : (OModulePresheaf.ofModules π M).SupportedIn ⊤ := by
  intro W hW
  have hW' : ((W : V.Opens) : Set V) = ∅ := by simpa using hW
  have hbot : (W : V.Opens) = ⊥ := TopologicalSpace.Opens.ext (by simpa using hW')
  have : Subsingleton Γ(V, (W : V.Opens)) := by rw [hbot]; infer_instance
  exact Module.subsingleton Γ(V, (W : V.Opens)) _

end TwistEulerCharPolynomial

theorem solution
    {k : Type u} [Field k] {n : ℕ} {Z : Scheme.{u}}
    (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsClosedImmersion ι] :
    ∃ P : Polynomial ℚ, P.natDegree ≤ n ∧
      ∀ d : ℕ,
        ((ProjSpace.twist (ι ≫ ProjSpace.π k n) ι d).eulerChar (ProjSpace.stdCoverPullback ι) : ℚ) = P.eval (d : ℚ) := by
  classical
  obtain ⟨L, 𝔓, h𝔓, hL⟩ := AlgebraicGeometry.ProjSpace.exists_projPresentation_toProj_eq_and_locallyTrivial ι
  have hdim : topologicalKrullDim Z ≤ n := AlgebraicGeometry.ProjSpace.topologicalKrullDim_le_of_isClosedImmersion ι

  have : IsProper (ι ≫ ProjSpace.π k n) := inferInstance

  have h1 : ∀ x : Z, ∃ U : Z.Opens, x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj (𝟙_ Z.Modules) ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) :=
    fun x => ⟨⊤, trivial, ⟨Scheme.Modules.pullbackTensorUnitObjIso (⊤ : Z.Opens).ι⟩⟩

  obtain ⟨p, hp, hpev⟩ :=
    OModulePresheaf.exists_polynomial_forall_eulerChar_tensor_tensorPow_eq_monoidalV2 (ι ≫ ProjSpace.π k n)
      (ProjSpace.stdCoverPullback ι) (𝟙_ Z.Modules)
      (OModulePresheaf.isCoherent_ofModules_of_locallyTrivial _ _ h1)
      (OModulePresheaf.isQuasicoherent_ofModules_of_locallyTrivial _ _ h1)
      ⊤ (TwistEulerCharPolynomial.supportedIn_top _) n ((topologicalKrullDim_subspace_le Z _).trans hdim) L hL
  refine ⟨p, hp, fun d => ?_⟩
  rw [← hpev d]
  congr 1

  have hlam := OModulePresheaf.nonempty_cechEquiv_ofModules_of_iso (ι ≫ ProjSpace.π k n) (λ_ (L.tensorPow d))
    (ProjSpace.stdCoverPullback ι)
  rw [TwistEulerCharPolynomial.eulerChar_eq_of_nonempty_equiv (ProjSpace.stdCoverPullback ι) hlam.1 hlam.2.1]
  symm

  have key : ∀ (φ : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsAffineHom φ],
      𝔓.toProj = φ →
      (OModulePresheaf.ofModules (ι ≫ ProjSpace.π k n) (L.tensorPow d)).eulerChar (ProjSpace.stdCoverPullback φ) =
        (ProjSpace.twist (ι ≫ ProjSpace.π k n) φ d).eulerChar (ProjSpace.stdCoverPullback φ) := by
    intro φ _ hφ
    subst hφ
    obtain ⟨e, -, hnat, hbij⟩ :=
      Scheme.Modules.ProjPresentation.exists_linearMap_sections_tensorPow_twistObj_monoidalV2 𝔓 d
    refine TwistEulerCharPolynomial.eulerChar_eq_of_natFamily (F := OModulePresheaf.ofModules _ (L.tensorPow d))
      (G := ProjSpace.twist _ 𝔓.toProj d)
      { app := fun U => (e U).toAddMonoidHom
        smul := fun U r x => ?_
        natural := fun h x => hnat _ _ h x } (ProjSpace.stdCoverPullback 𝔓.toProj) ?_
    ·
      let := Scheme.TwoAffineOpenCover.algebraOfHom (ι ≫ ProjSpace.π k n) U
      show e U (r • x) = r • e U x
      rw [OModulePresheaf.ofModules_algebraMap_smul]
      erw [(e U).map_smul]
      exact (ProjSpace.twistObj.algebraMap_smul r (e U x)).symm
    · intro i s
      exact hbij _ (s.1 0).down ((ProjSpace.stdCoverPullback 𝔓.toProj).inter_le s 0)
  exact key ι h𝔓
end S_AlgebraicGeometry_ProjSpace_exists_polynomial_natDegree_le_forall_eulerChar_twist_stdCoverPullback_eq
end FermatProofs
section


universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.ProjSpace.exists_polynomial_natDegree_le_forall_eulerChar_twist_stdCoverPullback_eq
    {k : Type u} [Field k] {n : ℕ} {Z : Scheme.{u}}
    (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsClosedImmersion ι] :
    ∃ P : Polynomial ℚ, P.natDegree ≤ n ∧
      ∀ d : ℕ,
        ((ProjSpace.twist (ι ≫ ProjSpace.π k n) ι d).eulerChar (ProjSpace.stdCoverPullback ι) : ℚ) = P.eval (d : ℚ) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_ProjSpace_exists_polynomial_natDegree_le_forall_eulerChar_twist_stdCoverPullback_eq.solution
end
namespace FermatProofs.S_AlgebraicGeometry_ProjSpace_exists_polynomial_natDegree_le_forall_finrank_H0_twist_eq_of_forall_subsingleton_HSucc


universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

namespace C5Sol

p2m_open "AlgebraicGeometry.OModulePresheaf~twist" in

theorem eulerChar_eq_finrank_H0 {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}
    [Nontrivial R] (F : AlgebraicGeometry.OModulePresheaf π) (K : V.OrderedAffineCover) [Nonempty K.ι]
    (hvan : ∀ i : ℕ, Subsingleton (F.HSucc K i)) :
    F.eulerChar K = (Module.finrank R (F.H0 K) : ℤ) := by
  rw [eulerChar_def]
  rw [Finset.sum_eq_single_of_mem (0 : ℕ) (Finset.mem_range.2 Fintype.card_pos)]
  · simp [cechFinrank_zero]
  · intro i hi hne
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
    have := hvan j
    rw [cechFinrank_succ, Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]

end C5Sol

theorem solution
    {k : Type u} [Field k] {n : ℕ} {Z : Scheme.{u}}
    (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsClosedImmersion ι] (D : ℕ)
    (hvan : ∀ d : ℕ, D ≤ d → ∀ i : ℕ,
      Subsingleton ((ProjSpace.twist (ι ≫ ProjSpace.π k n) ι d).HSucc (ProjSpace.stdCoverPullback ι) i)) :
    ∃ P : Polynomial ℚ, P.natDegree ≤ n ∧
      ∀ d : ℕ, D ≤ d →
        (Module.finrank k ↥((ProjSpace.twist (ι ≫ ProjSpace.π k n) ι d).H0 (ProjSpace.stdCoverPullback ι)) : ℚ) = P.eval (d : ℚ) := by
  obtain ⟨P, hdeg, hP⟩ := AlgebraicGeometry.ProjSpace.exists_polynomial_natDegree_le_forall_eulerChar_twist_stdCoverPullback_eq ι
  refine ⟨P, hdeg, fun d hd => ?_⟩
  rw [← hP d]
  have : Nonempty (ProjSpace.stdCoverPullback ι).ι := ⟨ULift.up 0⟩
  rw [C5Sol.eulerChar_eq_finrank_H0 _ _ (hvan d hd)]
  push_cast
  rfl
end S_AlgebraicGeometry_ProjSpace_exists_polynomial_natDegree_le_forall_finrank_H0_twist_eq_of_forall_subsingleton_HSucc
end FermatProofs
section


universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.ProjSpace.exists_polynomial_finrank_H0_twist_eq_eval_of_vanishing
    {k : Type u} [Field k] {n : ℕ} {Z : Scheme.{u}}
    (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsClosedImmersion ι] (D : ℕ)
    (hvan : ∀ d : ℕ, D ≤ d → ∀ i : ℕ,
      Subsingleton ((ProjSpace.twist (ι ≫ ProjSpace.π k n) ι d).HSucc (ProjSpace.stdCoverPullback ι) i)) :
    ∃ P : Polynomial ℚ, P.natDegree ≤ n ∧
      ∀ d : ℕ, D ≤ d →
        (Module.finrank k ↥((ProjSpace.twist (ι ≫ ProjSpace.π k n) ι d).H0 (ProjSpace.stdCoverPullback ι)) : ℚ) = P.eval (d : ℚ) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_ProjSpace_exists_polynomial_natDegree_le_forall_finrank_H0_twist_eq_of_forall_subsingleton_HSucc.solution
end
