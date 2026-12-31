import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part24
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.TameInertia

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension AbsoluteGrothendieck.ResiduesAndForms.C.Res Matrix IntermediateField Filter Topology
open AbsoluteGrothendieck.CurveSurfaceGroup (Ine FixesMaxProPUnramifiedExtension)
variable {p : ℕ} [Fact p.Prime]
theorem mem_hasTopPowerWeightCofinally_of_mem_span {G : Type} [Group G] [TopologicalSpace G] {S : Set G} {l : G → ℂ_[p]} (h : l ∈ Submodule.span ℂ_[p] (AbsoluteGenusZero.PadicComplexHoms p S)) : l ∈ AbsoluteGenusZero.PadicComplexHoms p S :=
  Submodule.span_induction (fun _ h => h) ⟨continuous_const, by simp, by simp⟩ (fun _ _ _ _ a b => ⟨a.1.add b.1, fun x y => by simp [a.2.1, b.2.1, add_add_add_comm], fun x o => by simp [a.2.2 x o, b.2.2 x o]⟩)
    (fun c _ _ a => ⟨a.1.const_smul c, fun x y => by simp [a.2.1, mul_add], fun x o => by simp [a.2.2 x o]⟩) h
section
variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
theorem exists_algebraMap_eq_of_isAlgebraic₅ {z : F} (o : IsAlgebraic k z) : ∃ c, algebraMap k F c = z := minpoly.mem_range_of_degree_eq_one k z (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible o.isIntegral))
theorem algEquiv_mem_geometric_group {M : IntermediateField k F} (s : F ≃ₐ[M] F) : s ∈ Ge M := fun ⟨_, m⟩ => (exists_algebraMap_eq_of_isAlgebraic₅ m).elim fun c e => e ▸ s.commutes (algebraMap k M c)
variable [CharZero k] (hk : ∀ c : k, IsAlgebraic ℤ c)
include hk
theorem exists_algebraMap_eq_ringHom_algebraMap (s : F →+* F) (c : k) : ∃ d, algebraMap k F d = s (algebraMap k F c) := exists_algebraMap_eq_of_isAlgebraic₅ (((hk c).algHom (s.comp (algebraMap k F)).toIntAlgHom).extendScalars (RingHom.injective_int _))
end
end ProPGrothendieck.MotivicMarkedExtensions
