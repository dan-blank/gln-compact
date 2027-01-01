import Mathlib
import AnabelianGeometry.Foundations.GaloisRepresentations.WeilGroupCommutator.Reduction
import AnabelianGeometry.Foundations.GaloisRepresentations.WeilGroupCommutator.ResidueFieldAction
import AnabelianGeometry.Foundations.LocalFields.FrobeniusLift.OnRootsOfUnity
noncomputable section
open Classical Filter Matrix IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)

section A
variable {l : ℕ} [Fact l.Prime]

def AlgHomEqualizerField (φ ψ : ℂ_[l] →ₐ[ℚ_[l]] ℂ_[l]) : IntermediateField ℚ_[l] ℂ_[l] :=
  { AlgHom.equalizer φ ψ with
    inv_mem' := fun x hx => by
      show φ x⁻¹ = ψ x⁻¹
      have hx' : φ x = ψ x := hx
      rw [map_inv₀, map_inv₀, hx'] }

def IsometryAlgHom (hG0 : PadicSections.G.SectionDatumSenTheory.G0) (τ' : Au l) (hτ : Iso τ') : ℂ_[l] →ₐ[ℚ_[l]] ℂ_[l] :=
  { τ'.toRingHom with commutes' := fun a => ((hG0 l).2.2.1 τ' hτ).1 a }

theorem norm_pow_sub_lt_one_of_rootsOfUnity (x : Au l) (hx : ∀ z, ‖x z‖ = ‖z‖) (m : ℕ)
    (hr : ∀ (ζ : ℂ_[l]) (N : ℕ), 0 < N → ¬ l ∣ N → ζ ^ N = 1 → x ζ ^ l ^ m = ζ) :
    ∀ c, ‖c‖ ≤ 1 → ‖x c ^ l ^ m - c‖ < 1 := by
  intro c hc
  obtain ⟨ζ, hz, hcz⟩ := PadicSections.G.ArtinSchreierPicard.FrobeniusLiftReduction.teich PadicSections.G.ArtinSchreierPicard.ResidueTorsion.rs c hc
  have hq : 0 < l ^ m := pow_pos (Fact.out : l.Prime).pos m
  have hζσ : x ζ ^ l ^ m = ζ := by
    rcases hz with rfl | ⟨n, hn, hnl, hn1⟩
    · rw [map_zero, zero_pow hq.ne']
    · exact hr ζ n hn hnl hn1
  have hζ1 : ‖ζ‖ ≤ 1 := by
    rcases hz with rfl | ⟨n, hn, -, hn1⟩
    · simp
    · exact (PadicSections.G.ArtinSchreierPicard.FrobeniusLiftReduction.norm_root hn hn1).le
  have e : x c ^ l ^ m - c = (x c ^ l ^ m - x ζ ^ l ^ m) + (ζ - c) := by rw [hζσ]; ring
  rw [e]
  apply PadicSections.G.ArtinSchreierPicard.FrobeniusLiftReduction.lt_add
  · refine PadicSections.G.ArtinSchreierPicard.FrobeniusLiftReduction.pw (by rw [hx]; exact hc) (by rw [hx]; exact hζ1) ?_ _
    rw [← map_sub, hx]; exact hcz
  · rw [norm_sub_rev]; exact hcz
end A

end PadicSections.G.LocalCurveModels
