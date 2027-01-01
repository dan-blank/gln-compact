import Mathlib
import AnabelianGeometry.Foundations.GaloisRepresentations.WeilGroupCommutator.SaturationTransfer
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)

theorem Lf_one₂ (hN1 : N1) {l f : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ]
    {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} (E : El P b a ε) :
    E.C.LiftsCoefficientMap E.C (fun c => (1 : Au l) c ^ l ^ 0) ρ ((1 : (Module.End ℚ_[l] E.toSv.Z)ˣ).1.toAddMonoidHom) := by
  have hρ0 : 0 ≤ ρ := le_trans (inv_nonneg.2 (Nat.cast_nonneg l)) P.ul.2.2.1
  have h0 := lifts_id_id (l := l) hN1 E.C hρ0 P.ul.2.2.2.1
  have e1 : (fun c : ℂ_[l] => (1 : Au l) c ^ l ^ 0) = id := by funext c; simp
  have e2 : ((1 : (Module.End ℚ_[l] E.toSv.Z)ˣ) : Module.End ℚ_[l] E.toSv.Z).toAddMonoidHom = AddMonoidHom.id _ := by
    ext x; simp
  rw [e1, e2]; exact h0

theorem Wm_one_zero {l : ℕ} [Fact l.Prime] (k : FinitePadicSubfield l) : IsInverseFrobeniusPowerLift k (1 : Au l) 0 := ⟨fun z => rfl, fun c => Iff.rfl, fun c _ => by simp⟩

end PadicSections.G.LocalCurveModels
