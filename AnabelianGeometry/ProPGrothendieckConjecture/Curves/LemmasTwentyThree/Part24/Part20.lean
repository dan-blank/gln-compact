import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part04.Part06
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part04.Part10
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open IntermediateField ProPGrothendieck.CurveTowers.S ProPGrothendieck.CurveTowers.A.H ProPGrothendieck.CurveTowers.W.X
open scoped Pointwise
variable {p : ℕ} {X : S.CharPTower p}
structure x6H (X : S.CharPTower p) (V : OpenSubgroup X.F) {r : ℕ} (S : Fin (r + 1) → ValuationSubring X.E) (σ : X.k ≃+* X.k) (β : X.E → X.E) : Prop where
  hp : p.Prime
  ok : X.IsUnramifiedOrdinary
  gv : HasTwoPoleForms X S
  par : ∀ W, IsPlaceTrivialOnConstants X.k W → ∃ s, X.IsParameterAtPlace W s
  ev : ∀ W, IsPlaceTrivialOnConstants X.k W → ∀ a ∈ W, ∃ c, X.HasValueAtPlace₈ W a c
  con : ∀ a, (∀ W, IsPlaceTrivialOnConstants X.k W → a ∈ W) → ∃ c, a = algebraMap X.k X.E c
  q : ∀ W s, X.IsParameterAtPlace W s → ∃ m ∈ X.M V, W.valuation (m / X.d s) = 1
  od : ∀ W, IsPlaceTrivialOnConstants X.k W → ∀ a ≠ 0, ∃ n, HasOrderAt₂ X W a n
  be : IsLevelMapOver X V σ β
  fx : ∀ m ∈ LogFormsWithPolesInOrbits X V S ⊤, ∀ m' ∈ LogFormsWithPolesInOrbits X V S ⊤, β (m / m') = m / m'
  g : ∃ g₁ g₂ : X.F, g₁ ∉ V ∧ g₂ ∉ V ∧ ∀ ν₁ ∈ V, ∀ ν₂ ∈ V, ν₁ * g₁ ≠ ν₂ * g₂
variable {V : OpenSubgroup X.F} {r : ℕ} {S : Fin (r + 1) → ValuationSubring X.E} {σ : X.k ≃+* X.k} {β : X.E → X.E}
end ProPGrothendieck.CurveTowers.W
