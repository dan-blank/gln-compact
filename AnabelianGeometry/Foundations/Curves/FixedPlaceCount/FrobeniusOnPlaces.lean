import Mathlib
import AnabelianGeometry.Foundations.Curves.FixedPlaceCount.RestrictedAutomorphism

noncomputable section

namespace PadicSections
namespace G
namespace PlaceRestrictionFrobenius

open B GeometricTowerFields GeometricPlaceAction

set_option linter.unusedSectionVars false

variable {p : ℕ} {K : Type} [Field K] (L' : IntermediateField K (HE.Cl K)) [Algebra (kk p K) L']

def Phi (φ : HE.GK K) (hφk : ∀ a ∈ L', φ a ∈ L') (hφs : ∀ a ∈ L', ∃ b ∈ L', φ b = a)
    (hφc : ∀ c : kk p K, ∃ c2 : kk p K, φ (c : HE.Cl K) = c2)
    (h : ∀ c : kk p K, ((algebraMap (kk p K) L' c : L') : HE.Cl K) = c)
    (x : HPlace (kk p K) L') : HPlace (kk p K) L' :=
  ⟨x.1.comap (restrictAutToStableSubfield L' φ hφk), fun c => by
    obtain ⟨c2, hc2⟩ := hφc c
    have : restrictAutToStableSubfield L' φ hφk (algebraMap (kk p K) L' c) = algebraMap (kk p K) L' c2 := by
      apply Subtype.ext; rw [coe_restrictAut_apply, h, h, hc2]
    show restrictAutToStableSubfield L' φ hφk (algebraMap (kk p K) L' c) ∈ x.1
    rw [this]; exact x.2.1 c2, fun ht => x.2.2 (by
    ext a
    refine ⟨fun _ => ValuationSubring.mem_top _, fun _ => ?_⟩
    obtain ⟨b, hb, hba⟩ := hφs a a.2
    have : (⟨b, hb⟩ : L') ∈ x.1.comap (restrictAutToStableSubfield L' φ hφk) := by rw [ht]; exact ValuationSubring.mem_top _
    rw [ValuationSubring.mem_comap] at this
    have e : restrictAutToStableSubfield L' φ hφk ⟨b, hb⟩ = a := Subtype.ext (by rw [coe_restrictAut_apply]; exact hba)
    rwa [e] at this)⟩

def prj (hLL : LL p K ≤ L') (x : HPlace (kk p K) L') : ValuationSubring (LL p K) :=
  x.1.comap (IntermediateField.inclusion hLL).toRingHom

end PlaceRestrictionFrobenius
end G
end PadicSections
