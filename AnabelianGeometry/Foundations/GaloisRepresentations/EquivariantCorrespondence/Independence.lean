import Mathlib
import AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.SumIdentity
import AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.CommonExtension
import AnabelianGeometry.Foundations.GaloisRepresentations.CorrespondenceLevels.IntegerMultiples
import AnabelianGeometry.Foundations.RigidGeometry.LogarithmCancellation.Part05
noncomputable section
open Classical Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Ac OnK PicardTorsionBasis Fx)

theorem linearIndependent_smul_sum_comp {l : ℕ} [Fact l.Prime] {W Z H : Type} [AddCommGroup W] [Module ℚ_[l] W] [AddCommGroup Z]
    [Module ℚ_[l] Z] [AddCommGroup H] [Module ℚ_[l] H] {m a : ℕ} (Jw : Fin m → Fin a → Z →ₗ[ℚ_[l]] H) (io : W →ₗ[ℚ_[l]] Z)
    (Nw : Fin m → ℤ) (hN : ∀ q, Nw q ≠ 0) (h : LinearIndependent ℚ_[l] fun q => (∑ i, Jw q i) ∘ₗ io) :
    LinearIndependent ℚ_[l] fun q => (∑ i, Nw q • Jw q i) ∘ₗ io := by
  have h0 := h.units_smul (fun q => Units.mk0 ((Nw q : ℚ_[l])) (Int.cast_ne_zero.mpr (hN q)))
  convert h0 using 1
  funext q
  apply LinearMap.ext; intro x
  show (∑ i, Nw q • Jw q i) (io x) = ((Nw q : ℚ_[l]) • ((∑ i, Jw q i) ∘ₗ io)) x
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, Finset.smul_sum, Int.cast_smul_eq_zsmul]
end PadicSections.G.LocalCurveModels
