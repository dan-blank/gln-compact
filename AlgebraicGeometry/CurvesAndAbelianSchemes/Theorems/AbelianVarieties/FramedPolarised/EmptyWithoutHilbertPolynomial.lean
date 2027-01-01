import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.PullbackExists
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.GeometricFibreHilbertFunction
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.ModuliSpaces.HilbertFunctor.IdealOfClosedSubscheme
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.ModuliSpaces.HilbertFunctor.PointOfTruncatedIdeal
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.ModuliSpaces.HilbertFunctor.GeometricFibreSections
namespace FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isEmpty_of_not_exists_hilbertPolynomial


open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.HilbertFunctor NeronModelInfra GoodReductionJacobian
attribute [local instance] MvPolynomial.gradedAlgebra

theorem projPresentation_transport_aux {R : Type} [CommRing R] {X : Scheme.{0}} {M : X.Modules} {N : ℕ}
    {f f' : X ⟶ Spec (CommRingCat.of R)} (h : f = f') (𝔓 : Scheme.Modules.ProjPresentation M f N) :
    ∃ 𝔓' : Scheme.Modules.ProjPresentation M f' N, 𝔓'.toProj = 𝔓.toProj := by
  subst h; exact ⟨𝔓, rfl⟩

theorem solution
    (g N n : ℕ)
    (hP : ¬ ∃ (K : Type) (_ : Field K) (I : Ideal (MvPolynomial (Fin (N + 1)) K)),
      (∀ p ∈ I, ∀ d : ℕ, homogeneousComponent d p ∈ I) ∧
      ∃ d₁ : ℕ, ∀ d : ℕ, d₁ ≤ d → (Module.finrank K (piece I d) : ℚ) =
        (Polynomial.C ((N : ℚ) + 1) * Polynomial.X ^ g).eval (d : ℚ))
    (R : Type) [CommRing R] [Nontrivial R] :
    IsEmpty (FramedPolarisedAbelianScheme g N n R) := by
  classical
  refine ⟨fun X => absurd ?_ hP⟩

  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal R
  let : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  let k : Type := AlgebraicClosure (R ⧸ 𝔪)
  let : Algebra R k := ((algebraMap (R ⧸ 𝔪) k).comp (Ideal.Quotient.mk 𝔪)).toAlgebra

  obtain ⟨X', gA, hg, -, -, -, hframe⟩ :=
    AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_framedPolarised_isPullback (algebraMap R k) X

  have hι : IsClosedImmersion X'.frame.toProj := X'.frame_isClosedImmersion
  obtain ⟨I, hIhom, hIchar, P₀, D₀, hP₀⟩ :=
    AlgebraicGeometry.HilbertFunctor.exists_ideal_forall_mem_iff_app_awayToSection_eq_zero_and_polynomial N k X'.A X'.frame.toProj hι

  obtain ⟨q, hq⟩ :=
    AlgebraicGeometry.HilbertFunctor.exists_point_hilbertFunctionOf_forall_mem_iff_of_forall_finrank_piece_eq N k P₀ D₀ I hIhom hP₀

  obtain ⟨𝔓, h𝔓⟩ := projPresentation_transport_aux X'.frame.toProj_π.symm X'.frame

  obtain ⟨d₀, hd₀⟩ :=
    AlgebraicGeometry.HilbertFunctor.exists_forall_geomFibreH0Finrank_tensorPow_eq_hilbertFunctionOf_of_point N P₀ D₀ k q
      X'.A X'.frame.toProj hι
      (fun d hd F hF => (hq d hd F hF).trans (hIchar d F hF)) X'.pol X'.pol_isInvertible 𝔓 h𝔓

  have he : IsPullback gA (X'.frame.toProj ≫ ProjSpace.π k N) (X.frame.toProj ≫ ProjSpace.π R N)
      (Spec.map (CommRingCat.ofHom (algebraMap R k))) := by
    rw [X'.frame.toProj_π, X.frame.toProj_π]; exact hg
  have hpow := AlgebraicGeometry.FramedPolarisedAbelianScheme.geomFibreH0Finrank_natRec_tensor_eq_of_realisation g N n R X k
    X'.A X'.frame.toProj gA hι he hframe.symm X'.pol X'.pol_isInvertible 𝔓 h𝔓

  refine ⟨k, inferInstance, I, hIhom, max (max d₀ D₀) 1, fun d hd => ?_⟩
  have hd₀' : d₀ ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hd
  have hD₀' : D₀ ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hd
  have h1' : 1 ≤ d := le_trans (le_max_right _ _) hd
  have e1 := hd₀ d hd₀'
  have e2 := hpow d h1'
  have e3 := hP₀ d hD₀'

  have e4 : AlgebraicGeometry.HilbertFunctor.hilbertFunctionOf N P₀ D₀ d = Module.finrank k (AlgebraicGeometry.HilbertFunctor.piece I d) := by
    unfold AlgebraicGeometry.HilbertFunctor.hilbertFunctionOf
    rw [ite_eq_right (not_lt.mpr hD₀'), ← e3, Int.floor_natCast, Int.toNat_natCast]
  rw [← e4, ← e1, e2]
  push_cast
  simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
end S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isEmpty_of_not_exists_hilbertPolynomial
end FermatProofs
section


open MvPolynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.HilbertFunctor NeronModelInfra GoodReductionJacobian
attribute [local instance] MvPolynomial.gradedAlgebra

theorem AlgebraicGeometry.FramedPolarisedAbelianScheme.isEmpty_of_not_exists_hilbertPolynomial
    (g N n : ℕ)
    (hP : ¬ ∃ (K : Type) (_ : Field K) (I : Ideal (MvPolynomial (Fin (N + 1)) K)),
      (∀ p ∈ I, ∀ d : ℕ, homogeneousComponent d p ∈ I) ∧
      ∃ d₁ : ℕ, ∀ d : ℕ, d₁ ≤ d → (Module.finrank K (piece I d) : ℚ) =
        (Polynomial.C ((N : ℚ) + 1) * Polynomial.X ^ g).eval (d : ℚ))
    (R : Type) [CommRing R] [Nontrivial R] :
    IsEmpty (FramedPolarisedAbelianScheme g N n R) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_FramedPolarisedAbelianScheme_isEmpty_of_not_exists_hilbertPolynomial.solution
end
