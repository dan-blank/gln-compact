import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part05
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.ProfiniteGroups

noncomputable section
namespace ProPGrothendieck.CurveTowers.S
open IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G PowerSeries
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise
structure CharPTower (p : ℕ) where
  (k E F : Type)
  [k1 : Field k] [k2 : CharP k p] [k3 : IsAlgClosed k] [e1 : Field E] [e2 : Algebra k E] [f1 : Group F] [f2 : TopologicalSpace F] [f3 : MeasureValuedCocycles.Pf F] [a1 : MulSemiringAction F E] [a2 : SMulCommClass F k E]
  d : Derivation k E E
  x : E
attribute [instance] CharPTower.k1 CharPTower.k2 CharPTower.k3 CharPTower.e1 CharPTower.e2 CharPTower.f1 CharPTower.f2 CharPTower.f3 CharPTower.a1 CharPTower.a2
namespace CharPTower
variable {p : ℕ} (X : CharPTower p) (V : Subgroup X.F)
def IsFixedBySubgroup₆ (a : X.E) : Prop := ∀ γ ∈ V, γ • a = a
def IsParameterAtPlace (W : ValuationSubring X.E) (s : X.E) : Prop := IsPlaceTrivialOnConstants X.k W ∧ X.IsFixedBySubgroup₆ ⊤ s ∧ W.valuation s < 1 ∧ ∀ a, W.valuation a < 1 → W.valuation a ≤ W.valuation s
def HasValueAtPlace₈ (W : ValuationSubring X.E) (a : X.E) (c : X.k) : Prop := W.valuation (a - algebraMap _ _ c) < 1
def M : Set X.E := {m | (∃ f, X.IsFixedBySubgroup₆ V f ∧ m = X.d f / f) ∧ ∀ W s, X.IsParameterAtPlace W s → m / X.d s ∈ W}
def B (y : X.E) : Set X.E := {a | X.IsFixedBySubgroup₆ V a ∧ IsIntegral (Algebra.adjoin X.k {y}) a}
end CharPTower
def S1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (R B k : Type) [CommRing R] [CommRing B] [Algebra (ZMod p) R] [Algebra.FiniteType (ZMod p) R] [Algebra R B] [Field k] [CharP k p] [IsAlgClosed k] (s : B), IsIntegral R s → Algebra.adjoin R {s} = ⊤ →
  (∀ f g : B →+* k, f.comp (algebraMap R B) = g.comp (algebraMap R B) → f s = g s) → ∃ a r, s ^ p ^ a = algebraMap R B r
end ProPGrothendieck.CurveTowers.S
