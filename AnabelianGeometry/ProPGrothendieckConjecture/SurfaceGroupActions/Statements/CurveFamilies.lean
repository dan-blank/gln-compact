import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.GaussPoint
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.PeriodMatrix
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Reduction.Transport

noncomputable section
namespace ProPGrothendieck.CurveFamilyReduction
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.NodalCurveReduction (CoordinatisedFunctionField IsResidueMap₂ Fa DiscTree₂ IsTreeOfFinset NodalCurve IsElementaryAbelianQuotient LiesOverFixingCoordinate MapsPlace MapsVertex MapsDirection)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord gen)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Pointwise Classical
section
variable {K L : Type} [Field K] [Field L]
def Ine (θ : L → L) (R : ValuationSubring L) : Prop := ∀ f ∈ R, R.valuation (θ f - f) < 1
variable [Algebra K L] (O : ValuationSubring K) (𝒯 : DiscTree₂ K) (x : L)
def LiesOverDiscGaussPoint (j : 𝒯.I) (R : ValuationSubring L) : Prop := LiesOverGaussPoint O ((x - algebraMap K L (𝒯.c j)) / algebraMap K L (𝒯.ρ j)) R
def IsDirectionAt (R W : ValuationSubring L) : Prop := W < R ∧ ∀ a ∈ O, algebraMap K L a ∈ W
def Fr {Q : Type} [Group Q] (af : Q →* RingAut L) : Prop := ∀ j R W d, LiesOverDiscGaussPoint O 𝒯 x j R → IsDirectionAt O R W → PreservesValuationSubring₃ (af d) W → d = 1
variable {O 𝒯} in
def LiesOverDirection {k : Type} [Field k] {π : K → k} {M : CoordinatisedFunctionField K} (Φ : Fa O π M 𝒯.c 𝒯.ρ) (i : M.F → L) (R W : ValuationSubring L) (δ : Φ.GaussFamilyDirection) : Prop :=
  ∀ f, (i f ∈ R ↔ f ∈ Φ.R δ.1) ∧ (i f ∈ W ↔ f ∈ Φ.R δ.1 ∧ Φ.r δ.1 f ∈ δ.2.1)
end
def ForAllTowersWithDiscTree (S : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (k k₀ : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field k₀] [CharZero k₀] [IsAlgClosed k₀] (T : BranchedGaloisCover k Y.Q), ValuationSubring k → (k → k₀) → T.KK → DiscTree₂ k → Prop) : Prop :=
  SurfaceActionWeightCriterion.ForAllTowersWithValuation fun p _ Y k k₀ _ _ _ _ _ _ T O π x => ∀ 𝒯 B, IsTreeOfFinset O π 𝒯 B → IsUnramifiedOutside₄ x B → S p Y k k₀ T O π x 𝒯
end ProPGrothendieck.CurveFamilyReduction
