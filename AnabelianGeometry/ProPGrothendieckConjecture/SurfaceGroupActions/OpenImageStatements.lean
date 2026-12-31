import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CyclotomicSecondHomology
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoveringInertiaStatements

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionFirstCase
open Filter Topology IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M ProPGrothendieck.OpenSubgroupCriterionThirdCase AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix
section
variable {p : ℕ} [Fact p.Prime] (Y : ClosedProPSurfaceGroup p)
def Og {E : Type} (κ : E → MulAut Y.Q) (G : Set E) : Prop := ∃ N : ℕ, ∀ u v : Fin Y.g → Y.Q, (∀ l m : Y.ContinuousPadicHom, om p u v l.1 m.1 = om p Y.a Y.b l.1 m.1) →
  (∀ (l : Y.ContinuousPadicHom) i, (p : ℤ_[p]) ^ N ∣ (l.1 (u i / Y.a i)).toAdd ∧ (p : ℤ_[p]) ^ N ∣ (l.1 (v i / Y.b i)).toAdd) → ∃ e ∈ G, ∀ (l : Y.ContinuousPadicHom) i, l.1 (κ e (Y.a i)) = l.1 (u i) ∧ l.1 (κ e (Y.b i)) = l.1 (v i)
variable {Y} (Z : Ac Y) (A : Subgroup Z.E) (c : MulAut Y.Q)
def CommutesInOuterGroup : Prop := ∀ e ∈ A, ∃ q, c * Z.κ e = Z.κ e * c * MulAut.conj q
def CommutesOnHomology : Prop := ∀ O : OpenSubgroup Y.Q, (∀ κ : MulAut Y.Q, Continuous κ → ∀ u ∈ O, κ u ∈ O) → Z.HoldsNearOne A fun e => ∀ l : Y.Q → ℂ_[p], NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l → ∀ u ∈ O, l (Z.κ e (c u)) = l (c (Z.κ e u))
def GeometricCentraliserDiscrete : Prop := ∃ N : OpenSubgroup Y.Q, ∀ (U : OpenNormalSubgroup Z.E) (c : MulAut Y.Q), Continuous c → CommutesInOuterGroup Z (Z.pr.ker ⊓ U) c → (∀ q, (c q)⁻¹ * q ∈ N) → ∃ q, c = MulAut.conj q
variable {E : Type} [Group E] [TopologicalSpace E] {j : Y.Q →* E} {κ : E →* MulAut Y.Q} (W : Ba Y E j κ)
end
def UniversalActionExists : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p), ∃ Z' : Ac Y, (∀ (c : MulAut Y.Q) σ, Continuous c → ∃! e, Z'.κ e = c ∧ Z'.pr e = σ) ∧
  ∀ Z : Ac Y, ∃ φ : Z.E →* Z'.E, Continuous φ ∧ ∀ e, Z'.κ (φ e) = Z.κ e ∧ Z'.pr (φ e) = Z.pr e
def CentraliserAuxiliaryStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (Z : Ac Y) (U : OpenNormalSubgroup Z.E) (c : MulAut Y.Q), (∀ e, Z.H2 e) → IsOpen (Z.pr.range : Set (padicAbsGaloisGroup p)) → Z.HasOpenImage₂ → Continuous c →
  CommutesInOuterGroup Z (Z.pr.ker ⊓ U) c → CommutesOnHomology Z ⊤ c
def SmoothFibreRigidity : Prop := SurfaceActionWeightCriterion.AA fun _ _ Y Z A => ∀ X t S, Z.HasWeightsZeroOne₂ A → Z.HoldsNearOne A Z.H2 → Z.IsBoundedFibreOverLine A X t S → S.k = 0 → ∃ N : OpenSubgroup Y.Q, ∀ c : MulAut Y.Q, Continuous c → CommutesOnHomology Z A c → (∀ q, (c q)⁻¹ * q ∈ N) → ∃ q, c = MulAut.conj q
def DiscreteCentraliserOfOpenImage : Prop := SurfaceActionLimitTower.M.ForAllHigherBases fun p _ _ Z W => (∀ e, Z.H2 e) → Z.HasOpenImage₂ → SurfaceActionLimitTower.IsCompleteCurveGroup₂ p W.π ∧ GeometricCentraliserDiscrete Z
def GeometricElementsLift : Prop := OpenSubgroupCriterionThirdCase.ForAllSurfaceExtensionData fun p _ Y _ _ _ _ _ W => ∀ ι (Z : Ac Y) (V : HigherBaseExtension Z) i y, W.IsPadicBaseChange ι V i y → IsAlgClosed W.N → ∀ e, (∀ z, IsAlgebraic W.K z → W.Φ e z = z) → ∃ s : V.Ω ≃ₐ[Qb p] V.Ω, ∀ z, s (i z) = i (W.Φ e z)
end ProPGrothendieck.OpenSubgroupCriterionFirstCase
