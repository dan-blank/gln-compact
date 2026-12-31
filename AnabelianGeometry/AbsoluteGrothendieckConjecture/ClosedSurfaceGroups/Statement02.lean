import AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.Statement
namespace AbsoluteGrothendieck.ClosedSurfaceGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.ProPTreeDecomposition
open AbsoluteGrothendieck.InertiaProjectiveLifting (ActsOnFormByCyclotomicChar)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def InertiaOfOpenSubgroup (Γ : Subgroup (padicAbsGaloisGroup p)) : Subgroup (padicInertiaSubgroup p) := Γ.comap (padicInertiaSubgroup p).subtype
def IsSectionConjOverInertia {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] (π : E →* Γ)
    (ρ : InertiaOfOpenSubgroup p Γ →* MulAut π.ker) : Prop :=
  ∃ s : InertiaOfOpenSubgroup p Γ →* E, Continuous s ∧
    (∀ σ, ((π (s σ) : Γ) : padicAbsGaloisGroup p) = ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) ∧
    ∀ σ (f : π.ker), ((ρ σ f : π.ker) : E) = s σ * f * (s σ)⁻¹
def NoStableNoncuspidalClassInExtension {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (π : E →* Γ) {n : ℕ} (x : Fin n → π.ker) : Prop :=
  ∀ c : π.ker, MaxCyc c → c ∉ Cusp x → ¬ ∃ S : Finset π.ker, ∀ (γ : E) (c' : π.ker),
    (c' : E) = γ * c * γ⁻¹ → ∃ z ∈ S, ConjCyc z c'
def ExistsSectionGaloisGroupExtension : Prop := ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ),
    IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π → ProP p π.ker →
    ∃ ρ, IsSectionConjOverInertia p π ρ ∧ isJointlyContinuousAction p (InertiaOfOpenSubgroup p Γ) π.ker ρ
def NoStableClassPassesToInertia : Prop := ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ)
    (ρ : InertiaOfOpenSubgroup p Γ →* MulAut π.ker), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π →
    IsSectionConjOverInertia p π ρ →
    (∀ (g n : ℕ) (α β : Fin g → π.ker) (x : Fin n → π.ker), MarkedGaloisHypotheses p (InertiaOfOpenSubgroup p Γ) π.ker ρ α β x →
      NoStableNoncuspidalClassInExtension p π x → NoStableNoncuspidalClass p ρ x) ∧
    ∀ (g : ℕ) (a b : Fin g → (⊤ : Subgroup π.ker)), GalHypS p (InertiaOfOpenSubgroup p Γ) π.ker ρ → SurfSys p ⊤ g a b →
      ActsOnFormByCyclotomicChar p ρ a b → NoStableNoncuspidalClassInExtension p π (Fin.elim0 : Fin 0 → π.ker) → NoStableMaximalProcyclicClass p ρ

def CappedGroupWeightsZeroOne : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x →
    GaloisEigenclassElements p ρ ⊆ Cusp x → 1 ≤ g → ∀ Th, ThSpec p ρ ⊤ Th → 1 ≤ cappedWeightMultiplicity p x ⊤ Th 0 ∧ 1 ≤ cappedWeightMultiplicity p x ⊤ Th 1 ∧
      ∀ k : ℤ, k ≠ 0 → k ≠ 1 → (g = 1 → mult p (⊤ : Subgroup F) Th k = 0) ∧
        (mult p (⊤ : Subgroup F) Th k ≠ 0 → ∀ V : Subgroup F, IsOpen (V : Set F) → ∀ ThV,
          ThSpec p ρ V ThV → mult p V ThV k ≠ 0)

def WeightOccurrenceGaloisGroupExtension : Prop := ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ)
    (ρ : InertiaOfOpenSubgroup p Γ →* MulAut π.ker), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π →
    IsSectionConjOverInertia p π ρ →
    ∀ (g n : ℕ) (α β : Fin g → π.ker) (x : Fin n → π.ker), MarkedGaloisHypotheses p (InertiaOfOpenSubgroup p Γ) π.ker ρ α β x →
      NoStableNoncuspidalClassInExtension p π x → GaloisEigenclassElements p ρ ⊆ Cusp x ∧ OneDistributionPerCusp p (InertiaOfOpenSubgroup p Γ) π.ker ρ x ∧ UniformWeightsOpenGroups p (InertiaOfOpenSubgroup p Γ) π.ker ρ x ∧
      ∀ V N : Subgroup π.ker, IsOpen (V : Set π.ker) → IsOpen (N : Set π.ker) → N ≤ V →
        (∀ d ∈ Cusp x, d ∈ V → d ∈ N) → ∀ ThV ThN, ThSpec p ρ V ThV → ThSpec p ρ N ThN → ∀ k : ℤ,
          cappedWeightMultiplicity p x N ThN k + N.relIndex V * ((if k = 0 then 1 else 0) + (if k = 1 then 1 else 0)) =
            N.relIndex V * cappedWeightMultiplicity p x V ThV k + ((if k = 0 then 1 else 0) + (if k = 1 then 1 else 0))
def ConditionDOfWAtCuspsGaloisGroupExtension : Prop := ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (π : E →* Γ)
    (ρ : InertiaOfOpenSubgroup p Γ →* MulAut π.ker), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π →
    IsSectionConjOverInertia p π ρ →
    ∀ (g n : ℕ) (α β : Fin g → π.ker) (x : Fin n → π.ker), MarkedGaloisHypotheses p (InertiaOfOpenSubgroup p Γ) π.ker ρ α β x →
      OnlyWeightsZeroOne p ρ → ∀ c, ∃ ρ', IsSectionConjOverInertia p π ρ' ∧ AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p ρ' (x c) ∧ AbsoluteGrothendieck.MagnusFoxCusps.DepthAll p ρ'
end
end AbsoluteGrothendieck.ClosedSurfaceGroups
