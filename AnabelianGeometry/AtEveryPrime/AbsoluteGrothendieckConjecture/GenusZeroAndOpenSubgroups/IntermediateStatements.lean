import AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.IntermediateStatements
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Statement


namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def MirrorSideAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x →
    ∀ (D : Type) [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
    [TotallyDisconnectedSpace D] (G : ℕ) (A B : Fin G → (⊤ : Subgroup D)) (i i' : F →* D) (r : D →* F)
    (t : Fin n → D) (c0 : Fin n), Dbl p x A B i i' r t c0 →
    2 ≤ n → (∀ c : F, MaxCyc c → MaxCyc (i' c)) ∧ (∀ c c' : F, ConjCyc (i' c) (i' c') → ConjCyc c c') ∧
      (∀ b (y : F), OrthAll p (i' y) (i (x b)) ∧ OrthAll p (i (x b)) (i' y)) ∧
      ∀ c c' w w', WtC p ρ c w → WtC p ρ c' w' → w + w' ≠ 1 →
        OrthAll p (i c) (i' c') ∧ OrthAll p (i' c) (i c') ∧ OrthAll p (i' c) (i' c')

def G1Q_Cut_atEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (ρ' : H0 →* MulAut E) (π : F →* E), Continuous π →
    Function.Surjective π → (∀ σ z, π (ρ σ z) = ρ' σ (π z)) → FreeProPGaloisHypothesesAtEveryPrime p H0 F ρ →
    openSubgroupHomologyHodgeTate p H0 E ρ' ∧ (∀ d ∈ GaloisEigenclassElements p ρ, π d ∈ GaloisEigenclassElements p ρ') ∧ (OnlyWeightsZeroOne p ρ → OnlyWeightsZeroOne p ρ')

def WeightOneMultiplicityAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x →
    OnlyWeightsZeroOne p ρ → ∀ Th, ThSpec p ρ ⊤ Th → g + n - 1 ≤ mult p (⊤ : Subgroup F) Th 1

end

end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups
