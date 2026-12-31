import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GraphsOfSurfaceGroups.Defs

namespace ProPGrothendieck.SO.FiniteOrbits₃
open MulAut AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (Cusp)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup MarkedGroupWithDouble)
open ProPGrothendieck.SO.U (Og)
section
variable {Q E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] [TopologicalSpace E] (α : E →* MulAut Q)
def HasFiniteCyclicOrbit (x : Q) : Prop := ∀ᶠ e in nhds 1, ∃ q, α e x ∈ Cyc (q * x * q⁻¹)
def IsLocallyInnerOn (D : Subgroup Q) : Prop := ∀ᶠ e in nhds 1, ∃ f, ∀ d ∈ D, α e d = f * d * f⁻¹
end
def ForallProfiniteActions (Q : Type) [Group Q] [TopologicalSpace Q] (T : ∀ (E : Type) [Group E] [TopologicalSpace E], (E →* MulAut Q) → Prop) : Prop :=
  ∀ (E : Type) [Group E] [TopologicalSpace E] [MeasureValuedCocycles.Pf E] (α : E →* MulAut Q), (Continuous fun z : E × Q => α z.1 z.2) → conj.range ≤ α.range → T E α
def S1 : Prop := ForallSurfaceGroups fun _ _ Y => ForallProfiniteActions Y.Q fun _ _ _ α => (∀ᶠ e in nhds 1, HasMultiplier₂ (α e) 1) ∨ ∀ x y, HasFiniteCyclicOrbit α x → HasFiniteCyclicOrbit α y → Og x y
def GraphOfOrthogonalFamily : Prop := ForallSurfaceGroups fun p _ Y => ∀ S : Set Y.Q, S.Nonempty → 1 ∉ S → (∀ a ∈ S, ∀ b ∈ S, Og a b) → ∃ (k : ℕ) (G : CuspidalGraphOfGroups Y.Q k 0), 0 < k ∧ G.Good p (AbsoluteGrothendieck.NodalSurfaceGroup.nl _) Y.g ∧ G.Rig ∧ (∀ a ∈ S, ∃ i f, f * a * f⁻¹ ∈ Cyc (G.c i)) ∧
  (∀ i, MaxCyc (G.c i) ∧ ∃ a ∈ S, ∃ f, f * a * f⁻¹ ∈ Cyc (G.c i)) ∧ ForallProfiniteActions Y.Q fun _ _ _ α => (∀ i, HasFiniteCyclicOrbit α (G.c i)) → ∀ᶠ e in nhds 1, ∀ u, HasMultiplier₂ (α e) u → SurfaceGraphMultiplier.KeepsFlagsWithExponent (α e) u G
def ForallSurfaceGroupGraphs (T : ∀ (p : ℕ) [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (k : ℕ), CuspidalGraphOfGroups Y.Q k 0 → Prop) : Prop := ForallSurfaceGroups fun p _ Y => ∀ k (G : CuspidalGraphOfGroups Y.Q k 0), 0 < k → G.Good p (AbsoluteGrothendieck.NodalSurfaceGroup.nl _) Y.g → G.Rig → T p Y k G
end ProPGrothendieck.SO.FiniteOrbits₃
