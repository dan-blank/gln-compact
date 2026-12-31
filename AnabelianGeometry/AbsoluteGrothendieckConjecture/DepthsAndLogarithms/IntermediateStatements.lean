import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthsAndLogarithms.Statement
namespace AbsoluteGrothendieck.ConfigurationProductFibres
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section

variable (p : ℕ) [Fact p.Prime]
def LM_Cut : Prop := ∀ (h : ℕ) (f g : MvPowerSeries (Fin h) ℚ_[p]), MvPowerSeries.constantCoeff f = 1 →
  MvPowerSeries.constantCoeff g = 1 → formalLogarithm p (f * g) = formalLogarithm p f + formalLogarithm p g
def FormalLogarithmIntegrality : Prop := LM_Cut p → ∀ (h : ℕ) (f : MvPowerSeries (Fin h) ℤ_[p]),
  MvPowerSeries.constantCoeff f = 1 → ∃ μ : MvPowerSeries (Fin h) ℤ_[p],
    (p : ℚ_[p]) • μ.map PadicInt.Coe.ringHom =
      (p : ℚ_[p]) • formalLogarithm p (f.map PadicInt.Coe.ringHom) - formalLogarithm p (frob p (f.map PadicInt.Coe.ringHom))

def NonProcyclicIndependentCharacters : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (N : Subgroup F),
    ProP p F → SurfSys p ⊤ g a b → IsClosed (N : Set F) → (¬ ∃ c : F, N ≤ Cyc c) →
    ∃ (U : Subgroup F) (L L' : F → ℤ_[p]) (x y : F), IsOpen (U : Set F) ∧ N ≤ U ∧ IsHom p U L ∧
      IsHom p U L' ∧ x ∈ N ∧ y ∈ N ∧ L x * L' y ≠ L y * L' x
def InfinitelyManyProcyclicClasses : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (N U : Subgroup F)
    (L L' : F → ℤ_[p]) (x y : F), ProP p F → SurfSys p ⊤ g a b → IsClosed (N : Set F) →
    IsOpen (U : Set F) → N ≤ U → IsHom p U L → IsHom p U L' → x ∈ N → y ∈ N → L x * L' y ≠ L y * L' x →
    ∀ k : ℕ, ∃ c : Fin k → F, (∀ i, MaxCyc (c i)) ∧ (∀ i j, i ≠ j → ¬ ConjCyc (c i) (c j)) ∧
      ∀ i, ∃ M : ℕ, 0 < M ∧ c i ^ M ∈ N
def OrthogonalityTransferNormalOpen : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (W U : Subgroup F), ProP p F → IsOpen (W : Set F) →
    IsOpen (U : Set F) → U.Normal → U ≤ W → ∀ (g g' : ℕ) (a b : Fin g → W) (a' b' : Fin g' → U),
    SurfSys p W g a b → SurfSys p U g' a' b' → ∀ y y' : F, y ∈ U → y' ∈ U →
    (∀ s : F, Orth p a' b' y (s⁻¹ * y' * s) ∧ Orth p a' b' (s⁻¹ * y' * s) y ∧
      Orth p a' b' y' (s⁻¹ * y * s) ∧ Orth p a' b' (s⁻¹ * y * s) y') → Orth p a b y y'
end
end AbsoluteGrothendieck.ConfigurationProductFibres
