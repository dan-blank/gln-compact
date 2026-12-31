import Mathlib
import AnabelianGeometry.Foundations.Families.MarkedCurves.GaloisActionOnPlaces

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

variable {K : Type} [Field K]

theorem below_act₆ (g : HE.GK K) (w : ValuationSubring (HE.Cl K)) :
    HE.below (HE.act g w) = HE.below w := by
  ext x
  show g.symm (algebraMap K (HE.Cl K) x) ∈ w ↔ algebraMap K (HE.Cl K) x ∈ w
  rw [AlgEquiv.commutes]

theorem inertAt_conj {i : HE.GK K} (g : HE.GK K) {w : ValuationSubring (HE.Cl K)}
    (hi : HE.InertAt i w) : HE.InertAt (g * i * g⁻¹) (HE.act g w) := by
  have h := GaloisActionValuationRings.inert_conj g⁻¹ i (HE.act g w) (by rwa [GaloisActionValuationRings.act_inv])
  simpa using h

theorem frobAt_conj₂ {F : HE.GK K} (g : HE.GK K) {w : ValuationSubring (HE.Cl K)}
    (hF : HE.FrobAt F w) : HE.FrobAt (g * F * g⁻¹) (HE.act g w) := by
  have hq := congrArg (fun u : ValuationSubring K => Nat.card (IsLocalRing.ResidueField u))
    (below_act₆ g w)
  unfold HE.FrobAt
  rw [hq]
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · rw [GaloisActionValuationRings.mem_act, GaloisActionValuationRings.mem_act]
    have e : g.symm ((g * F * g⁻¹) a) = F (g.symm a) := by simp [AlgEquiv.mul_apply]
    rw [e, hF.1]
  · have e : HE.act g w = w.comap (g.symm : HE.Cl K ≃+* HE.Cl K).toRingHom := rfl
    rw [e, GaloisActionValuationRings.vlt_comap]
    have hm : g.symm a ∈ w := (GaloisActionValuationRings.mem_act g w a).1 ha
    have e2 : (g.symm : HE.Cl K ≃+* HE.Cl K) ((g * F * g⁻¹) a -
        a ^ Nat.card (IsLocalRing.ResidueField (HE.below w))) =
        F (g.symm a) - (g.symm a) ^ Nat.card (IsLocalRing.ResidueField (HE.below w)) := by
      simp [AlgEquiv.mul_apply]
    rw [e2]
    exact hF.2 _ hm

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
