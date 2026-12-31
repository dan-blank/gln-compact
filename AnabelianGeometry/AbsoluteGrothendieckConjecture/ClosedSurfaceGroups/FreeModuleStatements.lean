import AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.StableSubspaceStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.SurfaceGroupStatements

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def SurfaceWeightOneVector : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), GalHypS p H0 F ρ → SurfSys p ⊤ g a b → AbsoluteGrothendieck.InertiaProjectiveLifting.ActsOnFormByCyclotomicChar p ρ a b →
    OnlyWeightsZeroOne p ρ → ∀ V : Subgroup F, IsOpen (V : Set F) → ∃ c : ℝ, ∀ (k : ℕ) (V' S : Subgroup F),
      (∀ v, v ∈ V' ↔ v ∈ V ∧ ∀ l, DeterminantFactorization.AbH p ρ V l → (p : ℤ_[p]) ^ k ∣ l v) → V' ≤ S → S ≤ V →
      ∀ (Ω : Type) [NormedField Ω] [NormedAlgebra ℂ_[p] Ω] [IsUltrametricDist Ω] (Y : ContinuousPadicComplexHoms p V' →ₗ[ℂ_[p]] Ω),
        (∀ φ : ContinuousPadicComplexHoms p V', (φ : V' → ℂ_[p]) ∈ HomsOfWeight₂ p ρ V' 0 → Y φ = 0) →
        (∀ s ∈ S, ∀ φ φ' : ContinuousPadicComplexHoms p V', (∀ u u' : V', (u' : F) = s * u * s⁻¹ →
          (φ' : V' → ℂ_[p]) u = (φ : V' → ℂ_[p]) u') → Y φ' = Y φ) →
        ∀ C : ℝ, (∀ (l : F → ℤ_[p]) (φ : ContinuousPadicComplexHoms p V'), DeterminantFactorization.AbH p ρ V' l →
          (∀ u : V', (φ : V' → ℂ_[p]) u = padicIntToComplexPadic p (l u)) → ‖Y φ‖ ≤ C) →
        ∀ (l : F → ℤ_[p]) (φ : ContinuousPadicComplexHoms p V'), DeterminantFactorization.AbH p ρ V l → (∀ u : V', (φ : V' → ℂ_[p]) u = padicIntToComplexPadic p (l u)) →
          ‖Y φ‖ ≤ (p : ℝ) ^ (2 * (k : ℝ) + c) * C / (V'.relIndex S : ℝ)

def Inv2 {S : Type} [CommRing S] {R m q : ℕ} (E : Matrix (Fin R) (Fin m) S) (W : Matrix (Fin R) (Fin q) S)
    (La : Matrix (Fin m) (Fin R) S) (La' : Matrix (Fin q) (Fin R) S) (g : S) : Prop :=
  g ≠ 0 ∧ La * E = g • (1 : Matrix (Fin m) (Fin m) S) ∧ La * W = 0 ∧ La' * E = 0 ∧
    La' * W = g • (1 : Matrix (Fin q) (Fin q) S)
def IsEigensectionConnection {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R m q : ℕ} (β : (Fin h → ℤ_[p]) → CC)
    (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (E : Matrix (Fin R) (Fin m) (PowerSeries CC))
    (W : Matrix (Fin R) (Fin q) (PowerSeries CC)) (La : Matrix (Fin m) (Fin R) (PowerSeries CC))
    (La' : Matrix (Fin q) (Fin R) (PowerSeries CC)) (g : PowerSeries CC)
    (Γ : Matrix (Fin m) (Fin m) (PowerSeries CC)) : Prop :=
  Inv2 E W La La' g ∧ Hol β g ∧ (∀ i j, Hol β (E i j)) ∧ (∀ i j, Hol β (La i j)) ∧ (∀ i j, Hol β (La' i j)) ∧
  (∀ i j, Hol β (Γ i j)) ∧ (∀ i, ∃ a : CC, IsEig β T a fun r => W r i) ∧
  ∀ j, g • ThetaConnection T (fun r => E r j) = ((PowerSeries.X : PowerSeries CC) • fun r => (E * Γ) r j) +
    W.mulVec (La'.mulVec (ThetaConnection T fun r => E r j))
def IsEigensectionInSpan {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R m q : ℕ} (β : (Fin h → ℤ_[p]) → CC)
    (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (E : Matrix (Fin R) (Fin m) (PowerSeries CC))
    (W : Matrix (Fin R) (Fin q) (PowerSeries CC)) (La : Matrix (Fin m) (Fin R) (PowerSeries CC))
    (La' : Matrix (Fin q) (Fin R) (PowerSeries CC)) (g : PowerSeries CC) (x : CC)
    (v : Fin R → PowerSeries CC) : Prop :=
  IsEig β T x v ∧ g • v = E.mulVec (La.mulVec v) + W.mulVec (La'.mulVec v)

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem
