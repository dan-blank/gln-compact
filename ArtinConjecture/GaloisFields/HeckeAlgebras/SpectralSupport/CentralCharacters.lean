import ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
import ArtinConjecture.GaloisFields.AutomorphicForms.SpectralKernel.HeckeWordsLinear
import ArtinConjecture.GaloisFields.Adeles.Unimodularity.Main
import ForMathlib.Compatibility.MemLp
import ArtinConjecture.GaloisFields.Adeles.HeckeCharacters.CharacterOfGL1Form
import ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.NewtonUniqueness
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TranslatesRemainSquareIntegrable
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem integral_rightTranslate_eq (Z : Fix k r) (f : RamanujanSelberg.G k r → ℂ) (hinv : ∀ (a : RationalGeneralLinear k r) g, f (a.1 * g) = f g) (y : RamanujanSelberg.G k r) :
    ∫ g in Z.D, f (g * y) ∂Z.μ = ∫ g in Z.D, f g ∂Z.μ := by
  have := Z.h
  have : Z.μ.IsMulRightInvariant := (ArtinGalois.AdelicMeasuresSpectralDensities.zUni_holds k r Z).1
  set s : Set (RamanujanSelberg.G k r) := (fun g => g * y⁻¹) ⁻¹' Z.D with hsdef
  have hmp : MeasurePreserving (· * y) Z.μ Z.μ := measurePreserving_mul_right Z.μ y
  have hemb : MeasurableEmbedding (· * y : RamanujanSelberg.G k r → RamanujanSelberg.G k r) := (Homeomorph.mulRight y).measurableEmbedding
  have h1 := hmp.setIntegral_preimage_emb hemb f s
  have hpre : (· * y) ⁻¹' s = Z.D := by
    ext g; simp [s]
  rw [hpre] at h1
  rw [h1]
  have hs : IsFundamentalDomain (RationalGeneralLinear k r) s Z.μ :=
    Z.fd.preimage_of_equiv (measurePreserving_mul_right Z.μ y⁻¹).quasiMeasurePreserving Function.bijective_id
      (fun g x => by show g.1 * x * y⁻¹ = g.1 * (x * y⁻¹); exact mul_assoc _ _ _)
  have : Countable (RationalGeneralLinear k r) := by
    have : Countable (GL (Fin r) k) := Function.Injective.countable
      (f := fun g : GL (Fin r) k => (fun i j => g.val i j : Fin r → Fin r → k))
      fun a b h => Units.ext (Matrix.ext fun i j => congrFun (congrFun h i) j)
    exact (Set.countable_range (Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)))).to_subtype
  exact hs.setIntegral_eq Z.fd (fun a g => hinv a g)

theorem scalarMatrix_mul_comm {A : Type} [CommRing A] (n : ℕ) (u : Aˣ) (g : GL (Fin n) A) :
    RamanujanSelberg.blockScalarDiagonal n u * g = g * RamanujanSelberg.blockScalarDiagonal n u := by
  have e : ((RamanujanSelberg.blockScalarDiagonal n u : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) = Matrix.diagonal fun _ => (u : A) := by
    simp [RamanujanSelberg.blockScalarDiagonal]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, e]
  ext i j
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

theorem unit_of_bdd {c : ℂ} (hc : c ≠ 0) {B : ℝ} (h1 : ∀ m : ℕ, ‖c‖ ^ m ≤ B) (h2 : ∀ m : ℕ, ‖c⁻¹‖ ^ m ≤ B) :
    ‖c‖ = 1 := by
  have hpos : 0 < ‖c‖ := norm_pos_iff.2 hc
  have a : ‖c‖ ≤ 1 := by
    by_contra h
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt B (not_le.mp h)
    exact absurd (h1 m) (not_le.mpr hm)
  have b : 1 ≤ ‖c‖ := by
    by_contra h
    have h' : 1 < ‖c⁻¹‖ := by rw [norm_inv]; exact (one_lt_inv₀ hpos).2 (not_le.mp h)
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt B h'
    exact absurd (h2 m) (not_le.mpr hm)
  exact le_antisymm a b

end ArtinGaloisProofs.TranslatesRemainSquareIntegrable
