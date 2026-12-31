import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PlaneStatements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FrattiniTrivialStatements

noncomputable section
namespace ProPGrothendieck.SO.P
open ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
def CompactAutomorphismGroups : Prop := ForallSurfaceGroups fun p _ Y => IsCompactOverInner (In Y) ∧ (∀ k : MulAut Y.Q, (C.IsFrattiniTrivial p k → HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k) ∧ (Continuous k → ∃ n ≠ 0, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (k ^ (n : ℕ)))) ∧ ∀ D : Subgroup (MulAut Y.Q), IsCompactOverInner D → IsCompactOverInner (D ⊓ Subgroup.closure {k | HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k}) ∧
  (D ≤ Subgroup.closure {k | HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k} → (∀ T, VirtuallySolubleAction.ForAllFrattiniTrivialCompactGroups T → T p Y.Q D) ∧ ∀ s ∈ Subgroup.normalizer (D : Set _), HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ s → ∃ G, IsCompactOverInner G ∧ D ≤ G ∧ s ∈ G ∧ G ≤ Subgroup.closure {k | HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k} ⊓ Subgroup.normalizer (D : Set _) ∧
    ∀ t : MulAut Y.Q, t ∈ Subgroup.normalizer (D : Set _) → Continuous t → Commute s t → t ∈ Subgroup.normalizer (G : Set (MulAut Y.Q))) ∧
  ∀ s : MulAut Y.Q, (∀ n ≠ 0, PowerKeptOnFlags D s → PowerKeptOnFlags D (s ^ (n : ℕ))) ∧ (Continuous s → s ∈ Subgroup.normalizer (D : Set _) → s ∈ Subgroup.normalizer (D ⊓ Subgroup.closure {k | HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k} : Subgroup _) ∧ ∀ U, IsOpenCharacteristicSubgroup U → s ∈ Subgroup.normalizer (K3 p D U : Set (MulAut Y.Q)))
def PlanesFromVectors : Prop := ForAllGroupRingPairs fun p _ Q _ _ _ _ θ d U => ∀ (O : Subgroup Q) (V : Submodule ℂ_[p] (Q → ℂ_[p])) (T N : Module.End ℂ_[p] V) (β κ : ℂ_[p]) u (m : ℕ), U ≤ O → (∀ l : V, IsZeroExtendedHom O l.1 ∧ lw θ l = T l ∧ lw d l = N l) → T * N + κ • N = N * T →
  ((T - β • 1) ^ m) u = 0 → N u ≠ 0 → N (N u) = 0 → T (N u) = (β - κ) • N u → ∃ x a, IsWeightPlane θ d (β - κ) β U x a
end ProPGrothendieck.SO.P
