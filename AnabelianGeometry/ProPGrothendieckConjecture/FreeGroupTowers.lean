import AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupStatement
import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Defs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.NoNode.HyperplaneCocycleStatement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.JetStatements

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClassGroupPTorsion IntermediateField ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck.L0 (Qb chi form)
variable (p : ℕ) [Fact p.Prime]
section
variable {k G : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group G] [TopologicalSpace G]
variable (G) in
def Fr (r : ℕ) : Prop := p ≠ 2 ∧ ProP p G ∧ 2 ≤ r ∧ ∃ e, FreeSys p (⊤ : Subgroup G) r e
abbrev rk (V : Subgroup G) (r : ℕ) : ℕ := V.index * (r - 1) + 1
def Max (T : BranchedGaloisCover k G) (r : ℕ) : Prop := ∃ (n : ℕ) (S : Finset (Place k T.KK)), IsFunctionFieldOfGenus k (fx k T.af ⊤) n ∧ S.Nonempty ∧ 2 * n + S.card ≤ r + 1 ∧
  ∀ O d, d ≠ 1 → ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af d O O → ∃ O0 ∈ S, ∃ f, ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af f O0 O
variable (T : BranchedGaloisCover (Qb p) G)
end
variable (k k' G : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k'] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (r : ℕ)
def FreeProPSchreierTorsionFree : Prop := Fr p G r → (∀ d : G, IsOfFinOrder d → d = 1) ∧ (∃ s : Finset G, (Subgroup.closure (s : Set G)).topologicalClosure = ⊤) ∧
  ∀ V : Subgroup G, IsOpen (V : Set G) → Fr p V (rk V r)
variable (K : Type) [Field K] [Algebra K k] [Algebra.IsAlgebraic K k]
end ProPGrothendieck.FreeGroupTowers
