import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.StatementsCurveGroup

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.W
open Multiplicative Filter Topology Function AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M Matrix
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SurfaceGroupOuterActions.K (HasWeightsZeroOneAlong)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups)
open Subgroup (centralizer)
section
variable {p : ℕ} [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] [TopologicalSpace E] (j : Q →* E) (κ : E →* MulAut Q) (r : E →* padicAbsGaloisGroup p)
def IsFiniteIndexLocalAction : Prop := p ≠ 2 ∧ ProP p Q ∧ Continuous j ∧ Injective j ∧ Continuous r ∧ IsOpen (r.range : Set (padicAbsGaloisGroup p)) ∧ r.comp j = 1 ∧ (∀ e q, j (κ e q) = e * j q * e⁻¹) ∧
  (∀ᶠ e in 𝓝 1, r e = 1 → e ∈ j.range) ∧ ∀ e, r e = 1 → ∃ k, e ^ p ^ k ∈ j.range
def Fn (𝓙 : Set (Set Q)) : Prop := TowerLevels₃.IsStableUnderAction κ (⋃₀ 𝓙) ∧ ∃ U : OpenSubgroup E, MarkedSurfaceGroups.ActsAsOnCurve p κ r U {p} 𝓙
def Gd (g : ℕ) : Prop := ∃ (k : ℕ) (G : CuspidalGraphOfGroups Q (k + 1) 0) (U : OpenSubgroup E), G.Good p Fin.elim0 g ∧ G.Rig ∧ (∀ e, ∃ (u : ℤ_[p]ˣ) (I : _), G.NatBy p G (κ e) u I) ∧ ∀ v, ∃ L : IntermediateField ℚ_[p] (PadicAlgCl p),
  FiniteDimensional ℚ_[p] L ∧ SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p {p} (MarkedSurfaceGroups.VertexEdgeMarkGroups G v) fun (σ : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) c => ∃ e ∈ U, ⇑σ = r e ∧ ∀ d, (c d).1 = κ e d
end
def ForallLocalActions (T : ∀ (p : ℕ) [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (E : Type) [Group E] [TopologicalSpace E], (Y.Q →* E) → (E →* MulAut Y.Q) → (E →* padicAbsGaloisGroup p) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (E : Type) [Group E] [TopologicalSpace E] [Pf E] j κ r, IsFiniteIndexLocalAction j κ r → T p Y E j κ r
def G1 : Prop := ForallLocalActions fun p _ Y _ _ _ _ κ r => HasWeightsZeroOneAlong p (κ ·) r Set.univ → (∀ᶠ e in 𝓝 1, NodalSurfaceGroup.ActsOnSecondHomologyBy p (tp Y.a) (tp Y.b) (κ e) (padicCyclotomicChar (r e) : ℤ_[p]ˣ)) → Fn κ r {{1}} ∨ Gd κ r Y.g
end ProPGrothendieck.MotivicMarkedExtensions.W
