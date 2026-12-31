import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part11
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part12

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.H
open ProPGrothendieck.CurveTowers.S Finsupp Module
open scoped Classical
variable {k E : Type} [Field k] [Field E] [Algebra k E]
variable {Q : Type} {W : Q → ValuationSubring E} {s : Q → E} {r : Q → E →ₗ[k] k} {K : IntermediateField k E}
variable (K W) in
def principalPartsGlobal (A : Q → E) : Prop := ∃ φ ∈ K, ∀ z, φ - A z ∈ W z
variable (hL : ∀ q, p2L (W q) (s q) (r q)) {D D' A : Q →₀ ℤ} {a : E}
variable (hc : ∀ a ∈ K, (∀ q, a ∈ W q) → ∃ c, a = algebraMap k E c) (ng : ∀ y, ¬ principalPartsGlobal W K (Pi.single y (s y)⁻¹))
include hc ng
variable (pp : ∀ y z (j : ℕ), ∃ c : k, principalPartsGlobal W K (Pi.single z ((s z)⁻¹ ^ (j + 1)) + c • (Pi.single y (s y)⁻¹ : Q → E)))
include pp
end ProPGrothendieck.CurveTowers.A.H
