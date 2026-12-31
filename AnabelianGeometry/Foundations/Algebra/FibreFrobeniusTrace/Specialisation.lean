import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace FibPtsFib

open Polynomial

variable {A0 R : Type} [CommRing A0] [CommRing R] (η : A0 →+* R) (F : A0[X])

def fibreSpecialization : AdjoinRoot F →+* AdjoinRoot (F.map η) := AdjoinRoot.map η F (F.map η) dvd_rfl

variable (σ : AdjoinRoot F →+* AdjoinRoot F)
  (hσ : ∀ c, fibreSpecialization η F (σ (AdjoinRoot.of F c)) = fibreSpecialization η F (AdjoinRoot.of F c))

end FibPtsFib
end G
end PadicSections
