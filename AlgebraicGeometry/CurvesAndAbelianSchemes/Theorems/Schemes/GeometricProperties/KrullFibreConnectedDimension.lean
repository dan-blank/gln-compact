import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.GeometricProperties.SmoothIrreducibleFibresOpen
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.KrullDimension.FibreSmoothPullback
namespace FermatProofs.S_AlgebraicGeometry_isConnected_preimage_and_topologicalKrullDim_eq_of_forall_geometricFibre

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
attribute [local instance] MvPolynomial.gradedAlgebra

namespace TopFibSol

theorem specMap_base_eq {R : Type} [CommRing R] {k : Type} [Field k] (x : R →+* k) (p : ↥(Spec (CommRingCat.of k))) :
    (Spec.map (CommRingCat.ofHom x)).base p = (⟨RingHom.ker x, RingHom.ker_isPrime x⟩ : PrimeSpectrum R) := by
  apply PrimeSpectrum.ext
  show (PrimeSpectrum.comap (CommRingCat.ofHom x).hom p).asIdeal = RingHom.ker x
  rw [PrimeSpectrum.comap_asIdeal, Ideal.eq_bot_of_prime p.asIdeal, ← RingHom.ker_eq_comap_bot]
  rfl

theorem exists_geometricPoint {R : Type} [CommRing R] (s : ↥(Spec (CommRingCat.of R))) :
    ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (x : R →+* k), RingHom.ker x = s.asIdeal := by
  refine ⟨AlgebraicClosure s.asIdeal.ResidueField, inferInstance, inferInstance,
    (algebraMap s.asIdeal.ResidueField (AlgebraicClosure s.asIdeal.ResidueField)).comp (algebraMap R s.asIdeal.ResidueField), ?_⟩
  rw [RingHom.ker_comp_of_injective _ (algebraMap s.asIdeal.ResidueField _).injective, Ideal.ker_algebraMap_residueField]

theorem topologicalKrullDim_preimage_eq {X Y : Scheme.{0}} (p : X ⟶ Y) [Subsingleton ↥Y] (q : ↥Y) :
    topologicalKrullDim ↥(p.base ⁻¹' {q}) = topologicalKrullDim ↥X := by
  have : p.base ⁻¹' {q} = Set.univ := by
    ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]; exact Subsingleton.elim _ _
  rw [this]
  exact IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ ↥X).isHomeomorph

end TopFibSol

theorem solution
    {R : Type} [CommRing R] {Z : Scheme.{0}} (f : Z ⟶ Spec (CommRingCat.of R))
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f] (g : ℕ)
    (h : ∀ (s : ↥(Spec (CommRingCat.of R))) (k : Type) [Field k] [IsAlgClosed k] (x : R →+* k),
        RingHom.ker x = s.asIdeal →
        Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom x))) ∧
        IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x))) ∧
        topologicalKrullDim ↥(pullback f (Spec.map (CommRingCat.ofHom x))) = g)
    (s : ↥(Spec (CommRingCat.of R))) :
    _root_.IsConnected (f.base ⁻¹' {s}) ∧ topologicalKrullDim ↥(f.base ⁻¹' {s}) = g := by
  classical
  obtain ⟨k, _, _, x, hx⟩ := TopFibSol.exists_geometricPoint s
  obtain ⟨hsm, hirr, hdim⟩ := h s k x hx
  have hs : (Spec.map (CommRingCat.ofHom x)).base (IsLocalRing.closedPoint k) = s := by
    rw [TopFibSol.specMap_base_eq]; exact PrimeSpectrum.ext hx

  have hrange : Set.range (pullback.fst f (Spec.map (CommRingCat.ofHom x))).base = f.base ⁻¹' {s} := by
    rw [Scheme.Pullback.range_fst]
    congr 1
    ext t
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨p, rfl⟩; rw [Subsingleton.elim p (IsLocalRing.closedPoint k), hs]
    · rintro rfl; exact ⟨_, hs⟩
  have hirr' : IsIrreducible (f.base ⁻¹' {s}) := by
    rw [← hrange, ← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ (X := ↥(pullback f (Spec.map (CommRingCat.ofHom x))))).image _
      (pullback.fst f (Spec.map (CommRingCat.ofHom x))).base.hom.continuous.continuousOn
  have hconn : _root_.IsConnected (f.base ⁻¹' {s}) := hirr'.isConnected
  refine ⟨hconn, ?_⟩

  have hfs : Smooth f := by
    obtain ⟨-, hV⟩ := AlgebraicGeometry.isOpen_setOf_smooth_irreducibleSpace_geometricFibre_of_isProper_of_flat f g
    have htop : Smooth (f ∣_ ⊤) := hV ⊤ (fun t _ k _ _ x hx => h t k x hx)
    exact AlgebraicGeometry.IsZariskiLocalAtTarget.of_iSup_eq_top (P := @Smooth) (f := f) (fun _ : Unit => ⊤) (by simp) (fun _ => htop)
  have hd := AlgebraicGeometry.topologicalKrullDim_preimage_eq_of_isPullback_of_smooth_of_isConnected f hfs
    (Spec.map (CommRingCat.ofHom x)) (pullback.snd f (Spec.map (CommRingCat.ofHom x)))
    (pullback.fst f (Spec.map (CommRingCat.ofHom x))) (IsPullback.of_hasPullback _ _) (IsLocalRing.closedPoint k)
    (by rw [hs]; exact hconn)
  rw [TopFibSol.topologicalKrullDim_preimage_eq, hs] at hd
  rw [← hd, hdim]
end S_AlgebraicGeometry_isConnected_preimage_and_topologicalKrullDim_eq_of_forall_geometricFibre
end FermatProofs
section

open CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian open AlgebraicGeometry hiding PolarisedAbelianScheme
attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.isConnected_preimage_and_topologicalKrullDim_eq_of_forall_geometricFibre
    {R : Type} [CommRing R] {Z : Scheme.{0}} (f : Z ⟶ Spec (CommRingCat.of R))
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f] (g : ℕ)
    (h : ∀ (s : ↥(Spec (CommRingCat.of R))) (k : Type) [Field k] [IsAlgClosed k] (x : R →+* k),
        RingHom.ker x = s.asIdeal →
        Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom x))) ∧
        IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom x))) ∧
        topologicalKrullDim ↥(pullback f (Spec.map (CommRingCat.ofHom x))) = g)
    (s : ↥(Spec (CommRingCat.of R))) :
    _root_.IsConnected (f.base ⁻¹' {s}) ∧ topologicalKrullDim ↥(f.base ⁻¹' {s}) = g := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_isConnected_preimage_and_topologicalKrullDim_eq_of_forall_geometricFibre.solution
end
