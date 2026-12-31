import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part24.Part15
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part04.Part14

noncomputable section
namespace ProPGrothendieck.CurveTowers.W.X
open IntermediateField ProPGrothendieck.CurveTowers.S Filter Topology
open ProPGrothendieck.CurveTowers.A.H hiding IsUnramifiedOrdinaryGenusOne TowerRootsFormsAndMaps ForAllCurvesWithFunction ForAllCurvesWithPlaces
open scoped Pointwise
variable {p : ℕ} {X : S.CharPTower p} {U U' V : Subgroup X.F} {W W' : ValuationSubring X.E} {a b s s' m m' μ : X.E} {γ : X.F} {I : Type} {S : I → ValuationSubring X.E} {σ : X.k ≃+* X.k} {β : X.E → X.E}
structure xK (X : CharPTower p) : Prop where
  pp : p.Prime
  ok : X.IsUnramifiedOrdinary
  pa : ∀ W, IsPlaceTrivialOnConstants X.k W → ∃ s, X.IsParameterAtPlace W s
  ev : ∀ W, IsPlaceTrivialOnConstants X.k W → ∀ a ∈ W, ∃ c : X.k, hasValueAt₂ (E := X.E) W a c
  od : ∀ W, IsPlaceTrivialOnConstants X.k W → ∀ a ≠ 0, ∃ n, HasOrderAt₂ X W a n
  ct : ∀ a, (∀ W, IsPlaceTrivialOnConstants X.k W → a ∈ W) → ∃ c, a = algebraMap X.k X.E c
  nz : ∀ {W s}, X.IsParameterAtPlace W s → ∃ m ∈ X.M ⊤, W.valuation (m / X.d s) = 1
  rg : ∀ {W s}, X.IsParameterAtPlace W s → ∀ a ∈ W, X.d a / X.d s ∈ W
end ProPGrothendieck.CurveTowers.W.X
