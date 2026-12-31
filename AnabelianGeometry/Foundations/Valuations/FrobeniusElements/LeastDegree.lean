import AnabelianGeometry.Foundations.Statements.Places.Basic
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceLevels.FrobeniusConjugation
import AnabelianGeometry.Foundations.FundamentalGroups.TowerInstance.AutomorphismDegree
import AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.FrobeniusAndInertia
import AnabelianGeometry.Foundations.FundamentalGroups.AffineTower.ArtinSystemsInertia

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences
namespace InertiaConjugation₂

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

theorem charP_closure : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p

theorem hasFrobeniusDegree_of_frobenius {g : HE.GK K} {w : ValuationSubring (HE.Cl K)} {n : ℕ} (h : HE.Fr p g w n) : HasFrobeniusDegree₃ p g n :=
  fun _ ⟨_, hM, hc⟩ => AutomorphismDegreeMod.fr_apply p h hM hc

theorem fix_closure {g : HE.GK K} {T : Set (HE.Cl K)} (hT : ∀ x ∈ T, g x = x) :
    ∀ x ∈ Subfield.closure T, g x = x := by
  intro x hx
  have hle : Subfield.closure T ≤ RingHom.eqLocusField (g : HE.Cl K →+* HE.Cl K) (RingHom.id _) :=
    Subfield.closure_le.2 fun y hy => by simpa using hT y hy
  simpa using hle hx

theorem inert_conj' {i : HE.GK K} {w : ValuationSubring (HE.Cl K)} (h : HE.InertAt i w) (c : HE.GK K) :
    HE.InertAt (c * i * c⁻¹) (w.comap (c.symm : HE.Cl K →+* HE.Cl K)) := by
  obtain ⟨hW, hv⟩ := h
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · simp only [ValuationSubring.mem_comap, AlgEquiv.mul_apply, AlgEquiv.aut_inv]
    simp only [RingHom.coe_coe, AlgEquiv.symm_apply_apply]
    exact hW _
  · simp only [ValuationSubring.mem_comap, RingHom.coe_coe] at ha ⊢
    have h0 := hv _ ha
    rw [FrobeniusOnConstants.val_lt_one_iff] at h0 ⊢
    simp only [ValuationSubring.mem_comap, RingHom.coe_coe, AlgEquiv.mul_apply, AlgEquiv.aut_inv]
    have key : c.symm (c (i (c.symm a)) - a) = i (c.symm a) - c.symm a := by
      simp [map_sub]
    rcases h0 with h | h
    · left
      exact (map_eq_zero_iff _ c.symm.injective).mp (by rw [key, h])
    · right
      rwa [map_inv₀, key]

theorem inert_conj {i : HE.GK K} {w : ValuationSubring (HE.Cl K)} (h : HE.InertAt i w) (c : HE.GK K) :
    HE.InertAt (c * i * c⁻¹) (HE.act c w) := inert_conj' h c

end InertiaConjugation₂
end AffineCurveCorrespondences
end G
end PadicSections
