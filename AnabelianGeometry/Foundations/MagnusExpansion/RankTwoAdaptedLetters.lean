import AnabelianGeometry.Foundations.MagnusExpansion.SurfaceWordRing

namespace PadicSections
namespace MagnusFiltration

open Matrix

def SurfaceSymplecticForm {g : ℕ} {R : Type} [CommRing R] (s t : SL g → R) : R :=
  ∑ i : Fin g, (s (i, true) * t (i, false) - s (i, false) * t (i, true))

def zeroFirstPair {g : ℕ} {R : Type} [Zero R] (hg : 1 ≤ g) (s : SL g → R) : SL g → R :=
  fun i => if i.1 = ⟨0, hg⟩ then 0 else s i

def S2Adapted (p : ℕ) [Fact p.Prime] (g : ℕ) (hg : 2 ≤ g)
    (κ : (SL g → ℤ_[p]) ≃ₗ[ℤ_[p]] (SL g → ℤ_[p])) : Prop :=
  ∀ s t : SL g → ℤ_[p], SurfaceSymplecticForm (κ.symm s) (κ.symm t) =
    s (⟨0, by omega⟩, true) * t (⟨0, by omega⟩, false) -
      s (⟨0, by omega⟩, false) * t (⟨0, by omega⟩, true) +
    SurfaceSymplecticForm (κ.symm (zeroFirstPair (by omega) s)) (κ.symm (zeroFirstPair (by omega) t))

def SNormal {g : ℕ} (hg : 1 ≤ g) : List (SL g) → Prop
  | a :: b :: e => ¬ (a = (⟨0, hg⟩, false) ∧ b = (⟨0, hg⟩, true)) ∧ SNormal hg (b :: e)
  | _ => True

end MagnusFiltration
end PadicSections
