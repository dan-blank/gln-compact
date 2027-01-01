import GaussianModel.Foundations.Motives.Crossings.InertiaFrobenius

noncomputable section
namespace GaussianFoundations.Crossings
open Filter Rules MeasureTheory Set
open Motives (Onto constIndicatorProfile)
variable {Z Z' : Flow} {L : Lin} [World L] [Sheaves L] [Places L] {c : Curve L Z} [MovingDivisors c] [Graphs c] [GraphBoxes c] [Arith c] {p : Nat.Primes}

variable (Z) in
def ontoSelf : Onto Z Z := ⟨.id Z, Function.surjective_id, fun _ => rfl⟩

end GaussianFoundations.Crossings
