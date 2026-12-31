import AnabelianGeometry.Foundations.FieldTheory.GaloisHomomorphism.OfDatum

noncomputable section

namespace PadicSections
namespace G
namespace HomH

open HE

structure GaloisHomDatum (K L : Type) [Field K] [Field L] where
  PL : Set (ValuationSubring (Cl K))
  Omm : ℕ → Subfield (Cl L)
  Km : ℕ → IntermediateField K (Cl K)
  R : ℕ → Subring (Cl L)
  ev : ℕ → ValuationSubring (Cl K) → Cl L → Cl K

variable {K L : Type} [Field K] [Field L]

def Link (si : GK K →* GK L) (d : GaloisHomDatum K L) : Prop :=
  ∀ m, (∃ L' : IntermediateField L (Cl L), FiniteDimensional L L' ∧ L'.toSubfield = d.Omm m) ∧
    ∀ g : GK K, g ∈ (d.Km m).fixingSubgroup ↔ ∀ y ∈ d.Omm m, si g y = y

end HomH
end G
end PadicSections
