import AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.MetabelianJets

namespace AbsoluteGrothendieck.UniformWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.T0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

abbrev ActionCondition₂ : Type 1 := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F],
  (H0 →* MulAut F) → Prop
abbrev cM : ActionCondition₂ p := fun _ _ _ _ _ ρ => HasHodgeTateMetabelianJets p ρ
def ConditionPassesToQuotients (J : ActionCondition₂ p) : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E]
    (ρ' : H0 →* MulAut E) (π : F →* E), IsOpen (H0 : Set (padicInertiaSubgroup p)) → isJointlyContinuousAction p H0 F ρ → Continuous π →
    Function.Surjective π → (∀ (σ : H0) (z : F), π (ρ σ z) = ρ' σ (π z)) → J H0 F ρ → J H0 E ρ'
def PassesToOpenSubgroups₂ (J : ActionCondition₂ p) : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (V : Subgroup F) (H1 : Subgroup (padicInertiaSubgroup p)) (h : H1 ≤ H0) (ρ1 : H1 →* MulAut V), IsOpen (V : Set F) →
    IsOpen (H1 : Set (padicInertiaSubgroup p)) → isJointlyContinuousAction p H0 F ρ →
    (∀ (σ : H1) (v : V), ((ρ1 σ v : V) : F) = ρ ⟨σ, h σ.2⟩ v) → J H0 F ρ → J H1 V ρ1
end
end AbsoluteGrothendieck.UniformWeights
