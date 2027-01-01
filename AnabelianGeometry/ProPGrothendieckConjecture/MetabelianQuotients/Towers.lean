import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Defs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.NoNode.HyperplaneCocycleStatement
import AnabelianGeometry.ProPGrothendieckConjecture.Main
import AnabelianGeometry.ProPGrothendieckConjecture.DifferentialForms.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.WeightOneInjectivity.Reduction

noncomputable section
namespace ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField
open AbsoluteGrothendieck.L0 (Qb chi)
section
variable {k G : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (T : BranchedGaloisCover k G) {V : Subgroup G}
theorem tw_m (c : IsClosed (V : Set G)) {d} (h : ∀ z : fx k T.af V, T.af d z = z) : d ∈ V :=
  let ⟨_, a, b⟩ := exists_mem_closed_subgroup_eq_of_fixes T.lin.2 V c _ fun z o => h ⟨z, (tower_mem_fixedField_iff T V z).2 o⟩; T.inj b ▸ a
end
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] {T T' : BranchedGaloisCover (Qb p) G} {V V' : Subgroup G}
end ProPGrothendieck.MetabelianQuotients
