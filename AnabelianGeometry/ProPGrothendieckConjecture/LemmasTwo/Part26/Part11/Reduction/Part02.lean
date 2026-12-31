import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Assembly.Part02
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Levels

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
open ProPGrothendieck.MeasureValuedCocycles (Pf)
def FillsCusps {P P' : Type} [Group P] [TopologicalSpace P] [Group P'] [TopologicalSpace P'] (𝓘 : Set (Set P)) {O : Subgroup P} (r : O →* P') : Prop :=
  Continuous r ∧ Function.Surjective r ∧ (r.ker : Set O) = closure (Subgroup.closure {u : O | u.1 ∈ ⋃₀ 𝓘})
def FilledLayersClosedSurfaces : Prop := ForallExtensionPreservingSubgroupUnion fun l _ _ _ P _ _ _ _ _ _ _ _ _ 𝓘 _ _ _ => IsHyperbolicCurveGroup₂ l 𝓘 → ∀ O : OpenSubgroup P, ∃ (P' : Type) (_ : Group P') (_ : TopologicalSpace P') (_ : Pf P') (r : O.toSubgroup →* P') (g : ℕ) (a b : Fin g → P'),
  FillsCusps 𝓘 r ∧ AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.PreAll a b (Fin.elim0 : Fin 0 → P')
def SecondHyperbolicReductionStatement : Prop := ForallExtensionPreservingSubgroupUnion fun l _ _ _ P _ _ _ _ _ _ _ _ _ _ _ _ _ => ∀ g n (a b : Fin g → P) (x : Fin n → P), 3 ≤ 2 * g + n → AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.PreAll a b x → IsHyperbolicCurveGroup₂ l (MarkedSurfaceGroups.MarkInertiaGroups x)
end ProPGrothendieck.MotivicMarkedExtensions.T1.K
