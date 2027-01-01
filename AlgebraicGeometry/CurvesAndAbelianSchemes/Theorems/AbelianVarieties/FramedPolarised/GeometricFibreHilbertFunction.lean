import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GroupLawDescent.JacobianPullbackGroupLaw
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianPullbackToField
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.IsoOfSameMorphism
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.FibreSections.BaseChangeIsomorphism
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.FibreSections.OverField
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisationKernel.FiniteOfFiniteBySections
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Polarisation.TensorPowerVanishingAndRank
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.FramedPolarisedAbelianScheme
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ProjectiveSpace.HilbertFunctor
namespace FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_geomFibreH0Finrank_natRec_tensor_eq_of_realisation


p2m_open "MvPolynomial CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.HilbertFunctor NeronModelInfra GoodReductionJacobian"
attribute [local instance] MvPolynomial.gradedAlgebra

theorem natRec_eq_tensorPow {X : Scheme.{0}} (𝓛 : X.Modules) (d : ℕ) :
    (Nat.rec (motive := fun _ => X.Modules) (𝟙_ X.Modules) (fun _ M => M ⊗ 𝓛) d) = 𝓛.tensorPow d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    show (Nat.rec (motive := fun _ => X.Modules) (𝟙_ X.Modules) (fun _ M => M ⊗ 𝓛) d) ⊗ 𝓛 = 𝓛.tensorPow d ⊗ 𝓛
    rw [ih]

theorem isInvertible_tensorPow {X : Scheme.{0}} (𝓛 : X.Modules) (h : Scheme.Modules.IsInvertible 𝓛) (d : ℕ) :
    Scheme.Modules.IsInvertible (𝓛.tensorPow d) := by
  induction d with
  | zero => exact Scheme.Modules.isInvertible_unit X
  | succ d ih => rw [Scheme.Modules.tensorPow_succ]; exact ih.tensor_monoidalV2 h

theorem solution
    (g N n : ℕ) (R : Type) [CommRing R] (Xf : FramedPolarisedAbelianScheme g N n R)
    (k : Type) [Field k] [IsAlgClosed k] [Algebra R k]
    (Zk : Scheme.{0}) (ιk : Zk ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k)) (e : Zk ⟶ Xf.A)
    (hιk : IsClosedImmersion ιk)
    (he : CategoryTheory.IsPullback e (ιk ≫ ProjSpace.π k N) (Xf.frame.toProj ≫ ProjSpace.π R N)
      (Spec.map (CommRingCat.ofHom (algebraMap R k))))
    (hcomp : e ≫ Xf.frame.toProj = ιk ≫ ProjSpace.map R k N)
    (𝓛 : Zk.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (𝔓 : Scheme.Modules.ProjPresentation 𝓛 (ιk ≫ ProjSpace.π k N) N) (h𝔓 : 𝔓.toProj = ιk) :
    ∀ d : ℕ, 1 ≤ d →
      (Scheme.Modules.geomFibreH0Finrank (ιk ≫ ProjSpace.π k N)
        (Nat.rec (motive := fun _ => Zk.Modules) (𝟙_ Zk.Modules) (fun _ M => M ⊗ 𝓛) d) k (RingHom.id k) : ℕ) = (N + 1) * d ^ g := by
  intro d hd
  classical
  have he' : CategoryTheory.IsPullback e (ιk ≫ ProjSpace.π k N) Xf.f (Spec.map (CommRingCat.ofHom (algebraMap R k))) := by
    rw [← Xf.frame.toProj_π]; exact he

  obtain ⟨L', hL'mul, hL'one, hL'comm⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_forall_mul_comp_eq_of_isPullback Xf.f (ιk ≫ ProjSpace.π k N) e he' Xf.L
  have hc' : L'.IsCommutative := hL'comm Xf.comm
  have hA' : AbelianSchemePropertyBundle k (ιk ≫ ProjSpace.π k N) :=
    GoodReductionJacobian.AbelianSchemePropertyBundle.of_isPullback_of_field Xf.bundle k (algebraMap R k) (ιk ≫ ProjSpace.π k N) e he' L'
  have : IsProper (ιk ≫ ProjSpace.π k N) := hA'.proper
  have : Smooth Xf.f := Xf.bundle.smooth
  have hsrdX : SmoothOfRelativeDimension g Xf.f :=
    GoodReductionJacobian.RelativeGroupLaw.smoothOfRelativeDimension_of_forall_topologicalKrullDim_eq Xf.L g Xf.dim_fibre
  have : SmoothOfRelativeDimension g (ιk ≫ ProjSpace.π k N) :=
    haveI := smoothOfRelativeDimension_isStableUnderBaseChange (n := g)
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension g) he' hsrdX

  obtain ⟨𝔓e, -, h𝔓e_map, -⟩ := Scheme.Modules.ProjPresentation.exists_baseChange_of_isPullback he' Xf.frame
  have h𝔓e : 𝔓e.toProj = ιk := by
    apply (AlgebraicGeometry.ProjSpace.isPullback_map R k N).hom_ext
    · rw [h𝔓e_map, hcomp]
    · rw [𝔓e.toProj_π]
  obtain ⟨eL⟩ := Scheme.Modules.ProjPresentation.nonempty_iso_of_toProj_eq 𝔓 𝔓e (h𝔓.trans h𝔓e.symm)

  have h1 : Scheme.Modules.geomFibreH0Finrank (ιk ≫ ProjSpace.π k N) 𝓛 k (RingHom.id k) = N + 1 := by
    have h := Scheme.Modules.geomFibreH0Finrank_comp_eq_of_isPullback_of_iso (algebraMap R k) Xf.f (ιk ≫ ProjSpace.π k N) e he'
      Xf.pol 𝓛 ⟨eL.symm⟩ k (RingHom.id k)
    rw [← h, RingHom.id_comp]
    exact Xf.pol_finrank k (algebraMap R k)

  have hfs : Scheme.Modules.FiniteBySections 𝓛 (ιk ≫ ProjSpace.π k N) := by
    refine ⟨N, 𝔓, ?_⟩
    rw [h𝔓]
    have := hιk
    infer_instance
  have hdim' : ∀ s : ↥(Spec (CommRingCat.of k)), topologicalKrullDim ↥((ιk ≫ ProjSpace.π k N).base ⁻¹' {s}) = g := by
    intro s
    have hP := AlgebraicGeometry.topologicalKrullDim_preimage_pullback_snd_eq_of_smooth_of_isConnected (algebraMap R k) Xf.f
      Xf.bundle.connectedFibres g Xf.dim_fibre s
    rw [← hP]
    have hφ : he'.isoPullback.hom ≫ pullback.snd _ _ = ιk ≫ ProjSpace.π k N := he'.isoPullback_hom_snd
    let H : (↥Zk) ≃ₜ ↥(pullback Xf.f (Spec.map (CommRingCat.ofHom (algebraMap R k)))) :=
      TopCat.homeoOfIso (Scheme.forgetToTop.mapIso he'.isoPullback)
    have hH : ∀ x, H x = he'.isoPullback.hom.base x := fun x => rfl
    refine IsHomeomorph.topologicalKrullDim_eq _ (H.subtype (p := fun x => x ∈ (ιk ≫ ProjSpace.π k N).base ⁻¹' {s})
      (q := fun y => y ∈ (pullback.snd Xf.f (Spec.map (CommRingCat.ofHom (algebraMap R k)))).base ⁻¹' {s}) ?_).isHomeomorph
    intro x
    have hx : (pullback.snd Xf.f (Spec.map (CommRingCat.ofHom (algebraMap R k)))).base (he'.isoPullback.hom.base x) =
        (ιk ≫ ProjSpace.π k N).base x :=
      congrArg (fun φ : Zk ⟶ Spec (CommRingCat.of k) => φ.base x) hφ
    change (ιk ≫ ProjSpace.π k N).base x ∈ ({s} : Set _) ↔
      (pullback.snd Xf.f (Spec.map (CommRingCat.ofHom (algebraMap R k)))).base (H x) ∈ ({s} : Set _)
    rw [hH, hx]
  obtain ⟨hK, -⟩ := AlgebraicGeometry.Polarisation.kernelPts_finite_and_geomFibreH0Finrank_pos_of_finiteBySections k
    (ιk ≫ ProjSpace.π k N) L' hc' hA' g hdim' 𝓛 h𝓛 hfs

  have hΓ1 := Scheme.Modules.geomFibreH0Finrank_id_eq_finrank_sections k (ιk ≫ ProjSpace.π k N) 𝓛 h𝓛
  have hΓd := Scheme.Modules.geomFibreH0Finrank_id_eq_finrank_sections k (ιk ≫ ProjSpace.π k N) (𝓛.tensorPow d)
    (isInvertible_tensorPow 𝓛 h𝓛 d)
  have hRR := (AlgebraicGeometry.Polarisation.subsingleton_HSucc_and_finrank_eq_pow_mul_of_iso_tensorPow
    k (ιk ≫ ProjSpace.π k N) L' hc' hA' g 𝓛 h𝓛 hK (by rw [← hΓ1, h1]; exact Nat.succ_pos N) d hd (𝓛.tensorPow d) (Iso.refl _)).2
  rw [natRec_eq_tensorPow, hΓd, hRR, ← hΓ1, h1, Nat.mul_comm]
end S_AlgebraicGeometry_FramedPolarisedAbelianScheme_geomFibreH0Finrank_natRec_tensor_eq_of_realisation
end FermatProofs
section


open MvPolynomial CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.HilbertFunctor NeronModelInfra GoodReductionJacobian
attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.FramedPolarisedAbelianScheme.geomFibreH0Finrank_natRec_tensor_eq_of_realisation
    (g N n : ℕ) (R : Type) [CommRing R] (Xf : FramedPolarisedAbelianScheme g N n R)
    (k : Type) [Field k] [IsAlgClosed k] [Algebra R k]
    (Zk : Scheme.{0}) (ιk : Zk ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k)) (e : Zk ⟶ Xf.A)
    (hιk : IsClosedImmersion ιk)
    (he : CategoryTheory.IsPullback e (ιk ≫ ProjSpace.π k N) (Xf.frame.toProj ≫ ProjSpace.π R N)
      (Spec.map (CommRingCat.ofHom (algebraMap R k))))
    (hcomp : e ≫ Xf.frame.toProj = ιk ≫ ProjSpace.map R k N)
    (𝓛 : Zk.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (𝔓 : Scheme.Modules.ProjPresentation 𝓛 (ιk ≫ ProjSpace.π k N) N) (h𝔓 : 𝔓.toProj = ιk) :
    ∀ d : ℕ, 1 ≤ d →
      (Scheme.Modules.geomFibreH0Finrank (ιk ≫ ProjSpace.π k N)
        (Nat.rec (motive := fun _ => Zk.Modules) (𝟙_ Zk.Modules) (fun _ M => M ⊗ 𝓛) d) k (RingHom.id k) : ℕ) = (N + 1) * d ^ g := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_geomFibreH0Finrank_natRec_tensor_eq_of_realisation.solution
end
