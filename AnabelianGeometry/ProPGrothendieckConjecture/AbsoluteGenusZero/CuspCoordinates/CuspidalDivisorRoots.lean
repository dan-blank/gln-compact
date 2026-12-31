import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.DescentSteps
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CrossRatioCovering
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.TameInertia
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.RootsOfUnity
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.TowerAutomorphism
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Places

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative ProPGrothendieck.SurfaceActionLimitTower IntermediateField
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {r : ℕ} {P : Type} [Group P] [TopologicalSpace P] {S : CuspidalExtension.ProPSurfaceGroup p 0 r P} {k F : Type} [Field k] [Field F] [Algebra k F] {M : IntermediateField k F}
  {C : Set (ValuationSubring M)} {h : Ge M →* P} {O : Subgroup P} {x x' y z : F} {V W : ValuationSubring F} {a b : Cusp₂ S}
theorem trdeg_eq_one_of_isCurve (cv : Cv M C) : Algebra.trdeg k F = 1 := have := cv.2.2.2.1; (hs_tr M).symm.trans cv.2.1
variable [IsAlgClosed k]
theorem exists_algebraMap_eq_of_algebraic_constant (o : IsAlgebraic k z) : ∃ c, algebraMap k F c = z := minpoly.mem_range_of_degree_eq_one k z (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible o.isIntegral))
theorem exists_geometricGroup_eq_ringEquiv (g : F ≃+* F) (e : ∀ z ∈ M, g z = z) : ∃ s : Ge M, ∀ z, s.1 z = g z :=
  ⟨⟨.ofRingEquiv (f := g) fun z => e z z.2, (hs_mem _).2 fun _ o => let ⟨c, f⟩ := exists_algebraMap_eq_of_algebraic_constant o; e _ (f ▸ M.algebraMap_mem c)⟩, fun _ => rfl⟩
variable [CharZero k] [IsAlgClosed F] (cv : Cv M C)
include cv
omit [CharZero k] in
theorem exists_valuation_sub_algebraMap_lt_one₂ (v : IsPlaceTrivialOnConstants k V) (m : z ∈ V) : ∃ c : k, V.valuation (z - algebraMap k F c) < 1 := by
  obtain ⟨c, l⟩ := MarkedLine.exists_algebraicClosure_valuation_sub_lt_one (trdeg_eq_one_of_isCurve cv) v m
  obtain ⟨d, e⟩ := exists_algebraMap_eq_of_algebraic_constant (mem_algebraicClosure_iff.1 c.2)
  exact ⟨d, e ▸ l⟩
end ProPGrothendieck.AbsoluteGenusZero
