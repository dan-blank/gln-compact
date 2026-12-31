import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.GroupDatum

noncomputable section

namespace PadicSections
namespace G

variable {l : ℕ}

def sdEval {G : Type} [Group G] (H : Subgroup G) {n : ℕ} (ch : H →* Multiplicative (ZMod n))
    (x : G) : ZMod n := by
  classical exact if h : x ∈ H then Multiplicative.toAdd (ch ⟨x, h⟩) else 0

def sdRes (D : SdDatum l) : Prop :=
  ∀ (c : ℕ) (H : Subgroup D.E), IsOpen (H : Set D.E) →
    ∀ R : Finset (Option (Fin D.r) × D.E), sdReps (sdGen D) H R →
      (∀ ch : H →* Multiplicative (ZMod (l ^ c)), IsOpen (ch.ker : Set H) →
        ∑ x ∈ R, sdEval H ch (placeElement₂ H (sdGen D x.1) x.2) = 0) ∧
      (∀ f : Option (Fin D.r) × D.E → ZMod (l ^ c), ∑ x ∈ R, f x = 0 →
        ∃ ch : H →* Multiplicative (ZMod (l ^ c)), IsOpen (ch.ker : Set H) ∧
          ∀ x ∈ R, sdEval H ch (placeElement₂ H (sdGen D x.1) x.2) = f x)

def isUnramifiedDatumCharacter (D : SdDatum l) (H : Subgroup (DatumQuotientGroup D)) {n : ℕ} (ch : H →* Multiplicative (ZMod n)) :
    Prop :=
  ∀ (i : Fin D.r) (w : DatumQuotientGroup D), sdEval H ch (placeElement₂ H (quotientPlaceGenerators D i) w) = 0

def sdNm (D : SdDatum l) : Prop :=
  ∀ H : Subgroup (DatumQuotientGroup D), IsOpen (H : Set (DatumQuotientGroup D)) →
    ∃ (H' : Subgroup (DatumQuotientGroup D)) (hle : H' ≤ H), IsOpen (H' : Set (DatumQuotientGroup D)) ∧
      ∃ hfi : (H'.subgroupOf H).FiniteIndex,
        ∀ ch : H' →* Multiplicative (ZMod l), IsOpen (ch.ker : Set H') → isUnramifiedDatumCharacter D H' ch →
          (letI := hfi; MonoidHom.transfer
            (ch.comp (Subgroup.subgroupOfEquivOfLe hle).toMonoidHom)) = 1

def sdProLAut (D : SdDatum l) (ph : DatumQuotientGroup D ≃ₜ* DatumQuotientGroup D) : Prop :=
  ∀ N : Subgroup (DatumQuotientGroup D), N.Normal → IsOpen (N : Set (DatumQuotientGroup D)) → (∀ x, x ∈ N ↔ ph x ∈ N) →
    ∃ a : ℕ, ∀ x, (⇑ph)^[l ^ a] x * x⁻¹ ∈ N

end G
end PadicSections

end
