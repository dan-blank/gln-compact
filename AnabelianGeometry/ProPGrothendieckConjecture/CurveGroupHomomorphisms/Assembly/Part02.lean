import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Assembly.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.DoubleCover
import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.DoubleCoverCyclotomicAction
import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.FiniteConstants
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Assembly.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Descent.Main
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.MainFromForms

namespace ProPGrothendieck
theorem inH : ConstantDescentStatements := ⟨fun p _ k _ _ _ Q _ _ _ _ _ _ g a b K _ _ _ => bst_holds p k Q g a b K,
  fun p _ k _ _ _ Q _ _ _ _ _ _ g a b K _ _ _ => descent_to_countable_constants p k Q g a b K, emb⟩
theorem padicConstantsStatements_of_form_statements (h : ∀ (p : ℕ) [Fact p.Prime], KeyPointsOfMetabelianJets p ∧ FormsSpanStatement p ∧ FormDimensionCount p ∧ FormMapNatural p ∧ TOW p) : PadicConstantsStatements :=
  ⟨fun p _ => ine_holds₂ p, fun p _ Q _ _ _ _ _ _ _ a b => sta_holds p Q a b,
    fun p _ Q _ _ _ _ _ _ _ a b => let ⟨u, v, w, x, y⟩ := h p; (localTheorem_and_solutionUnique_of_forms p (PadicAlgCl p) Q a b u v w x y).1,
    fun p _ Q _ _ _ _ _ _ _ a b => iso_holds_surface p Q a b,
    fun p _ k _ _ _ Q _ _ _ _ _ _ _ a b => let ⟨u, v, w, x, y⟩ := h p; (localTheorem_and_solutionUnique_of_forms p k Q a b u v w x y).2⟩
theorem cm_IM : SurfaceQuotientExamples := im_of inF pk geometricGroup_comparison prp_holds restrictionToConstantsOpenSurjective_holds curveWithDoubleCoverExists_holds
theorem threePuncturedLineNonabelianQuotient_holds : ThreePuncturedLineNonabelianQuotient := threePuncturedLineNonabelianQuotient_of_quotientType inH pk geometricGroup_comparison restrictionToConstantsOpenSurjective_holds
end ProPGrothendieck
