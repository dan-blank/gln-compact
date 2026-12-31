import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.NormalisedGroupStatements
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.BasePoint
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.OpenImageReduction
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.SenOperator

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace Topology ProPGrothendieck.SurfaceGroupOuterActions.C
open ProPGrothendieck.SurfaceGroupOuterActions (Fr Fam bc IsInertiaSectionWithSenOperators IsSenOperator SenTheoryOnInertia cH)
variable {p : ℕ} [Fact p.Prime] {Γ : Type} [Group Γ] [TopologicalSpace Γ] (r : Γ →* padicAbsGaloisGroup p) (B : Subgroup Γ) (In : Γ → Prop)
  {X : Fr p} {E : Type} [Group E] [TopologicalSpace E] (pr : E →* X.E) (π : E →* Γ) (rb : X.E →* padicAbsGaloisGroup p)
structure inertiaCharacterFrame : Prop extends isBasePointData r B In where
  c1 : Continuous pr
  c2 : Continuous π
  c3 : Continuous rb
  op : IsOpenMap π
  cm : ∀ e, rb (pr e) = r (π e)
  chi : ∀ e, π e ∈ B → r (π e) ∈ padicInertiaSubgroup p → X.χ (pr e) = padicCyclotomicChar (r (π e))
  geo : ∀ q, rb (X.j q) = 1
  inj : ∀ x, X.κ x = 1 → rb x = 1 → x = 1
  lj : ∀ q, ∃ e, pr e = X.j q ∧ π e = 1
  ine : ∀ e, In (π e) → ∃ q, X.κ (pr e) = X.κ (X.j q)
variable {n : Type} [Fintype n] [DecidableEq n] {ρ : X.E →* Matrix n n ℚ_[p]}
variable {r B In pr π rb} [IsTopologicalGroup E] [CompactSpace E] (D : inertiaCharacterFrame r B In pr π rb)
include D
end ProPGrothendieck.IR
