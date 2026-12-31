import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part47
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part04.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part04.Part02
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.CharacterLifting.Main
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part08

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open ProPGrothendieck.CurveTowers.S ProPGrothendieck.CurveTowers.A.H
open scoped Classical
variable {k E : Type} [Field k] [Field E] [Algebra k E] {Q : Type} {W : Q → ValuationSubring E} {s δ : Q → E} {r : Q → E →ₗ[k] k} {K : IntermediateField k E}
def formPolesBoundedBy (W : Q → ValuationSubring E) (s δ : Q → E) (ω : E) (e : Q → ℤ) : Prop := ∀ q, ω / δ q * s q ^ e q ∈ W q
variable (hL : ∀ q, p2L (W q) (s q) (r q))
include hL
variable (RS : ∀ y, ∀ u ∈ K, (∀ z ≠ y, u / δ z ∈ W z) → r y (u / δ y) = 0)
include RS
variable (hc : ∀ a ∈ K, (∀ q, a ∈ W q) → ∃ c, a = algebraMap k E c) (bp : ∀ q, ∃ m ∈ K, formPolesBoundedBy W s δ m 0 ∧ (W q).valuation (m / δ q) = 1)
include hc bp
end ProPGrothendieck.CurveTowers.W
