import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Defs
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.LargestUnramifiedQuotient
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.FieldsBelowCurve
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.QuotientsThroughProP

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CurveSurfaceGroup AbsoluteGrothendieck.ClosedSurfaceTowers.Cv IntermediateField CurvesBelowTowersStatements
open AbsoluteGrothendieck.L0 (Qb)
theorem isProPSurfaceGroup_of_presentation_no_punctures {p : ℕ} {F : Type} [Group F] [TopologicalSpace F] {g : ℕ} {a b : Fin g → F} {x : Fin 0 → F} (hg : 2 ≤ g)
    (h : CurveSurfaceGroup.Pre p a b x) : IsProPSurfaceGroup p a b := by
  refine ⟨hg, (rel_nil_eq_prod_commutators a b x).symm.trans h.1, fun P _ _ hP α β hr => ?_⟩
  obtain ⟨t, ⟨h0, ha, hb, -⟩, hu⟩ := h.2 P hP α β Fin.elim0 ((rel_nil_eq_prod_commutators α β _).trans hr)
  exact ⟨t, ⟨h0, funext ha, funext hb⟩, fun t1 ⟨k0, ka, kb⟩ => hu t1 ⟨k0, congrFun ka, congrFun kb, fun c => c.elim0⟩⟩
end ProPGrothendieck
