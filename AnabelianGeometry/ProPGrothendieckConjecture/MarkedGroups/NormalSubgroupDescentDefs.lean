import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.WeightOneDefs
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.RamifiedTowerDefs

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Topology Matrix ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
open ProPGrothendieck.SurfaceGroupOuterActions.C (isBasePointData EventuallyMatrixRelation)
open ProPGrothendieck.SurfaceGroupOuterActions.K (HasWeightsZeroOneAlong Fr)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys)
def ForallMarkedExtensionWithSubset (T : ∀ (p : ℕ) [Fact p.Prime] (M : MarkedGroupWithDouble p) (E : Type) [Group E] [TopologicalSpace E], (M.Q →* E) → (E →* MulAut M.Q) → (E → padicAbsGaloisGroup p) → Set E → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (M : MarkedGroupWithDouble p) (Γ E : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    r (B : Subgroup Γ) In (j : M.Q →* E) (π : E →* Γ) (κ : E →* MulAut M.Q) (η : E → ℤ_[p]ˣ) (V : OpenSubgroup (padicInertiaSubgroup p)), isBasePointData r B In → Continuous j → Function.Injective j → Continuous π → Function.Surjective π →
    π.ker = j.range → (∀ e q, j (κ e q) = e * j q * e⁻¹) → (∀ e, In (π e) → ∃ q, κ e = MulAut.conj q) → (∀ e, ∃ τ, M.RaisesMarksToPower (κ e) (η e) τ) → (∀ e, π e ∈ B → ∀ t ∈ V, r (π e) = t.1 → η e = padicCyclotomicChar t.1) →
    MarkedSurfaceGroups.MovesEnough p M.a M.b M.x ((κ ·) '' {e | r (π e) = 1}) → T p M E j κ (r ∘ π) (π ⁻¹' B)
def J2 : Prop := ForallMarkedExtensionWithSubset fun p _ _ _ _ _ _ κ r S => HasWeightsZeroOneAlong p (κ ·) r S → W1 p κ r S
end ProPGrothendieck.MarkedSurfaceGroups
