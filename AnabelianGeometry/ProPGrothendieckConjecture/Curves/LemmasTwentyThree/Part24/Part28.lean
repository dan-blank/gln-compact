import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part24.Part27

noncomputable section
namespace ProPGrothendieck.CurveTowers.W.X
open IntermediateField ProPGrothendieck.CurveTowers.S Filter Topology
open ProPGrothendieck.CurveTowers.A.H hiding IsUnramifiedOrdinaryGenusOne TowerRootsFormsAndMaps ForAllCurvesWithFunction ForAllCurvesWithPlaces
open scoped Pointwise
variable {p : ℕ} {X : S.CharPTower p} {U U' V : Subgroup X.F} {W W' : ValuationSubring X.E} {a b s s' m m' μ : X.E} {γ : X.F} {I : Type} {S : I → ValuationSubring X.E} {σ : X.k ≃+* X.k} {β : X.E → X.E}
structure xD (X : CharPTower p) (U V : OpenNormalSubgroup X.F) {r : ℕ} (S : Fin (r + 1) → ValuationSubring X.E) (ω : X.E) (M : ℕ) (F : Fin r → X.E) : Prop where
  k : xK X
  gv : HasTwoPoleForms X S
  le : U.toSubgroup ≤ V.toSubgroup
  ne : ∃ γ, γ ∉ V
  o1 : ω ∈ levelSubfield X ⊤
  o2 : ∀ W, IsPlaceTrivialOnConstants X.k W → IsRegularFormAt X W ω
  f1 : ∀ j, HasDivisor₂ X ⊤ ![S j.succ, S 0] ![M, -M] (F j) ∧ ∀ i ≠ j, hasValueAt₂ (S i.succ) (F j) (1 : X.k)
  gl : ∀ (o : Bool) σ W W', (if o then AreGluedPlaces X U.toSubgroup S σ W W' else AreGluedPlaces X U.toSubgroup ![S 0] σ W W') → ∃ β, IsLevelMapOver X V.toSubgroup σ β ∧ carriesPlaceOnLevel V.toSubgroup β W W' ∧ β ω * X.d (β X.x) = ω ∧ (∀ m ∈ LogFormsWithPolesInOrbits X V.toSubgroup ![S 0] ⊤, β m * X.d (β X.x) = m) ∧
    (∀ a ∈ levelSubfield X V.toSubgroup, X.d (β a) = β (X.d a) * X.d (β X.x)) ∧ (∀ a ∈ levelSubfield X ⊤, β a ∈ levelSubfield X ⊤) ∧ ∀ j, o ∨ carriesPlaceOnLevel ⊤ β (S j.succ) (S j.succ) → β (F j) = F j
end ProPGrothendieck.CurveTowers.W.X
