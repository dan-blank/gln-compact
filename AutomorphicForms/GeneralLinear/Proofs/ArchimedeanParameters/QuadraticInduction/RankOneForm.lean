import AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.QuadraticInduction.PermutedPlaces
import AutomorphicForms.GeneralLinear.Proofs.AlgebraicNumberTheory.PlaceNorms.Part01

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.QuadraticInductionTheorem
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ArchimedeanParameters

section
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem infinite_proj_embedding_self (x : EE F) : pinf (infiniteInclusion x) = x := (InfiniteAdeleRing.ringEquiv_mixedSpace F).apply_symm_apply x

theorem det_place_embedding_real (A : UniformInfinitePlaces F ℝ (F →+* ℂ)) (i : F →+* ℂ) (t : GL (Fin 1) ℝ) :
    ((GeneralLinearGroup.det (jA A i t : G F 1) : (Ad F)ˣ) : Ad F) = 1 + infiniteInclusion (A.s i ((dt t : ℝˣ).val - 1)) := by
  simp [jA, UniformInfinitePlaces.infinitePlaceEmbedding₃, jE, emb, Matrix.det_unique, dt]

theorem finite_component_det_place_embedding_real (A : UniformInfinitePlaces F ℝ (F →+* ℂ)) (i : F →+* ℂ) (t : GL (Fin 1) ℝ) (v : Pl F) :
    pv v ((GeneralLinearGroup.det (jA A i t : G F 1) : (Ad F)ˣ) : Ad F) = 1 := by
  rw [det_place_embedding_real, map_add, map_one]
  have : pv v (infiniteInclusion (A.s i ((dt t : ℝˣ).val - 1))) = 0 := rfl
  rw [this, add_zero]

theorem tr_law (A : UniformInfinitePlaces F ℝ (F →+* ℂ)) (ρ : (F →+* ℂ) ≃ (F →+* ℂ)) (h : ∀ τ y, cT τ (A.E.symm y) = y (ρ τ)) (s : (F →+* ℂ) → ℝ)
    (χ : (Ad F)ˣ →* ℂ) (hA : AtT s χ) (τ₁ : F →+* ℂ) (t : GL (Fin 1) ℝ) :
    χ (GeneralLinearGroup.det (jA A (ρ τ₁) t : G F 1)) = ArchimedeanWhittaker.ch ((0, I * (s τ₁ : ℂ)) : CharacterEntry) (dt t) := by
  rw [hA _ (finite_component_det_place_embedding_real A _ t)]
  have g : ∀ τ, grA τ ((GeneralLinearGroup.det (jA A (ρ τ₁) t : G F 1) : (Ad F)ˣ) : Ad F) = 1 + Pi.single (M := fun _ => ℝ) (ρ τ₁) ((dt t : ℝˣ).val - 1) (ρ τ) := by
    intro τ
    rw [det_place_embedding_real, map_add, map_one]
    show 1 + cT τ (pinf (infiniteInclusion (A.s (ρ τ₁) _))) = _
    rw [infinite_proj_embedding_self]
    show 1 + cT τ (A.E.symm (Pi.single (ρ τ₁) _)) = _
    rw [h]
  simp_rw [g]
  rw [Finset.sum_eq_single τ₁]
  · simp [ArchimedeanWhittaker.ch, md, dd, mul_assoc]
  · intro τ _ hne
    rw [Pi.single_eq_of_ne (fun c => hne (ρ.injective c))]; simp
  · intro hh; exact absurd (Finset.mem_univ _) hh
end

end GeneralLinearForms.Proofs₂.QuadraticInductionTheorem
