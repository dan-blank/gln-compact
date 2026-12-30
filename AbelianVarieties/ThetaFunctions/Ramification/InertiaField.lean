import AbelianVarieties.ThetaFunctions.Ramification.InertiaFieldStatement
import AbelianVarieties.ThetaFunctions.Ramification.Part01

namespace Five.ArithmeticLemmas

open NumberField Module IntermediateField Polynomial
variable {p : ℕ} [hp : Fact p.Prime]

def mu (p : ℕ) [Fact p.Prime] : Set (PadicAlgCl p) := {ζ | ∃ N, ¬ p ∣ N ∧ ζ ^ N = 1}

end Five.ArithmeticLemmas
