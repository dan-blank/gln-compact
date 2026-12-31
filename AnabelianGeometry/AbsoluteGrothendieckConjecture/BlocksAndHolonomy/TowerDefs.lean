import AnabelianGeometry.AbsoluteGrothendieckConjecture.ThickLeaves.WeightStatement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.DifferentialModuleDefs

namespace AbsoluteGrothendieck.HolonomyTower
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 Filter Topology
noncomputable section

section
variable {p : ℕ} [Fact p.Prime]
abbrev ch {X : T0.Ctx p} (σ : X.H0) : ℂ_[p] := chi p ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)
abbrev ga {X : T0.Ctx p} (σ : X.H0) (x : ℂ_[p]) : ℂ_[p] := ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • x

structure Tow (X : T0.Ctx p) where
  V : Subgroup X.F
  b : ℕ
  b_pos : 1 ≤ b
  ζ : X.F → ℂ_[p]
  H : Subgroup X.H0
  H_open : ∃ H' : Subgroup (padicInertiaSubgroup p), IsOpen (H' : Set (padicInertiaSubgroup p)) ∧ H' ≤ X.H0 ∧
    ∀ σ : X.H0, σ ∈ H ↔ (σ : padicInertiaSubgroup p) ∈ H'
  hom : isContinuousHomToCp p V fun v => ζ v
  eig : ∀ σ ∈ H, ∀ v ∈ V, ζ (X.ρ σ v) = ch σ ^ (-(b : ℤ)) * ga σ (ζ v)
  ne : ∃ v ∈ V, ζ v ≠ 0
  opn : ∀ i, IsOpen (tow p X.ρ V i : Set X.F)
  anti : ∀ i, tow p X.ρ V (i + 1) ≤ tow p X.ρ V i
  keep : ∀ i, ∀ v ∈ V, ∀ σ ∈ H, ∀ y, v * X.ρ σ y * v⁻¹ ∈ tow p X.ρ V i ↔ y ∈ tow p X.ρ V i
  pw : ∀ i, ∀ y ∈ tow p X.ρ V i, y ^ p ∈ tow p X.ρ V (i + 1)
  ker : ∀ i (y : tow p X.ρ V i), (∀ φ ∈ HomsOfWeight₂ p X.ρ (tow p X.ρ V i) 1, φ y = 0) → (y : X.F) ∈ tow p X.ρ V (i + 1)
  small : ∀ ε : ℝ, 0 < ε → ∃ i0, ∀ i, i0 ≤ i → ∀ y ∈ tow p X.ρ V i, ‖ζ y‖ ≤ ε

abbrev Tow.W {X : T0.Ctx p} (T : Tow X) (i : ℕ) : Subgroup X.F := tow p X.ρ T.V i

end

variable (p : ℕ) [Fact p.Prime]

end
end AbsoluteGrothendieck.HolonomyTower
