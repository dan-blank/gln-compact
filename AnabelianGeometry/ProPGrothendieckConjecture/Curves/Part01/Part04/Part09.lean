import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part04
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part11
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part12
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part15
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part08
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Homomorphisms.SimplePoleForms

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.H
open IntermediateField ProPGrothendieck.CurveTowers.S Finset Module
open scoped Pointwise Polynomial
variable {p : ℕ} {X : S.CharPTower p} {t : X.E}
def valuationOrderCondition (W : ValuationSubring X.E) (d : ℤ) (a : X.E) : Prop := ∀ s, X.IsParameterAtPlace W s → a * s ^ d ∈ W
def levelDivisorCondition (V : Subgroup X.F) {I : Type} (S : I → ValuationSubring X.E) (d : I → ℤ) (a : X.E) : Prop := X.IsFixedBySubgroup₆ V a ∧ (∀ i, valuationOrderCondition (S i) (d i) a) ∧ ∀ W, PlaceCondition X V S W → a ∈ W
structure l4H (t : X.E) (o : ValuationSubring X.E → X.E → ℤ) : Prop where
  mul : ∀ {W a b}, IsPlaceTrivialOnConstants X.k W → a ≠ 0 → b ≠ 0 → o W (a * b) = o W a + o W b
  g : ∀ {W a} d, IsPlaceTrivialOnConstants X.k W → a ≠ 0 → (valuationOrderCondition W d a ↔ -d ≤ o W a)
  par : ∀ {W}, IsPlaceTrivialOnConstants X.k W → ∃ s, X.IsParameterAtPlace W s ∧ s ≠ 0 ∧ o W s = 1
  od : ∀ {W a n}, IsPlaceTrivialOnConstants X.k W → HasOrderAt₂ X W a n → a ≠ 0 ∧ o W a = n
  ev : ∀ {W a}, IsPlaceTrivialOnConstants X.k W → a ∈ W → ∃ c, a - algebraMap X.k X.E c ≠ 0 → 0 < o W (a - algebraMap X.k X.E c)
  con : ∀ a, (∀ W, IsPlaceTrivialOnConstants X.k W → a ∈ W) → ∃ c, a = algebraMap X.k X.E c
  log : ∀ {W}, IsPlaceTrivialOnConstants X.k W → ∃ e, valuationOrderCondition W 1 e ∧ ∀ f ≠ 0, X.d f / f / t - o W f * e ∈ W
  bas : ∀ {W s a} (V : OpenSubgroup X.F), X.IsParameterAtPlace W s → X.IsFixedBySubgroup₆ V a → ∃ b : Fin p → X.E, (∀ i, X.IsFixedBySubgroup₆ V (b i)) ∧ a = ∑ i, b i ^ p * s ^ i.1
  rr : ∀ (V : OpenSubgroup X.F) {I : Type} [Fintype I] (S : I → ValuationSubring X.E) (d : I → ℤ), PlacesInDistinctOrbits X V S → ∑ i, d i = 1 → ∃ a ≠ 0, levelDivisorCondition V S d a ∧ ∀ b, levelDivisorCondition V S d b → ∃ c : X.k, c • a = b
end ProPGrothendieck.CurveTowers.A.H
