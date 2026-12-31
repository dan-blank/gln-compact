import AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.FreeProPSchreier
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.GoodOverCusps
import AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.BranchPointsConstantExtension
import AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.FreeQuotientRank
import AnabelianGeometry.ProPGrothendieckConjecture.FreeQuotientExamples.PuncturedLine
import AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.DeepLevelWeights
import AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.Main
import AnabelianGeometry.ProPGrothendieckConjecture.Main
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.LevelMaps
import AnabelianGeometry.ProPGrothendieckConjecture.HigherDimensionalSources

noncomputable section
namespace ProPGrothendieck.HigherDimensionalSources
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
section
variable (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
variable (Q) in
def IsTopFGTorsionFreeGroupCondition : Prop := (∃ s : Finset Q, (Subgroup.closure (s : Set Q)).topologicalClosure = ⊤) ∧ (∀ d : Q, IsOfFinOrder d → d = 1) ∧ ∃ x y : Q, x * y ≠ y * x
theorem exists_noncommutative_pGroup : ∃ (P : Type) (_ : Group P) (_ : Finite P), IsPGroup p P ∧ ∃ x y : P, x * y ≠ y * x := by
  classical
  refine ⟨RegularWreathProduct (Multiplicative (ZMod p)) (Multiplicative (ZMod p)), inferInstance, inferInstance,
    IsPGroup.of_card (n := p + 1) (by simp [RegularWreathProduct.card, pow_succ]), ⟨Pi.mulSingle 1 (.ofAdd 1), 1⟩, ⟨1, .ofAdd 1⟩, fun e => ?_⟩
  simpa [Pi.mulSingle_apply] using congrFun (congrArg RegularWreathProduct.left e) 1
variable {p} [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
theorem gq_of_sf (h2 : p ≠ 2) (hP : ProP p Q) {g : ℕ} {a b : Fin g → Q} (h : IsProPSurfaceGroup p a b) : IsTopFGTorsionFreeGroupCondition Q := by
  classical
  obtain ⟨P, _, _, c, x, y, n⟩ := exists_noncommutative_pGroup p
  have := h.1
  obtain ⟨t, ⟨-, t2, -⟩, -⟩ := h.2.2 P c (fun i => if (i : ℕ) = 0 then x else y) 1 (by simp [rel])
  exact ⟨ClosedSurfaceTowers.CompleteCurveRecognition.as_fg hP (isProPSurfaceGroup_surfaceSystem_top h), tf_holds₂ p Q (tp a) (tp b) ⟨h2, hP, isProPSurfaceGroup_surfaceSystem_top h⟩, a ⟨0, by omega⟩, a ⟨1, by omega⟩, fun e => n (by
    simpa [show ∀ i, t (a i) = _ from congrFun t2] using congrArg t e)⟩
theorem gq_of_fe (h2 : p ≠ 2) (hP : ProP p Q) {r : ℕ} {a : Fin r → Q} (h : IsFreeProPOn₃ p a) : IsTopFGTorsionFreeGroupCondition Q := by
  classical
  obtain ⟨P, _, _, c, x, y, n⟩ := exists_noncommutative_pGroup p
  have := h.1
  obtain ⟨t, ⟨-, t2⟩, -⟩ := h.2 P c fun i => if (i : ℕ) = 0 then x else y
  obtain ⟨s1, s2, -⟩ := FreeGroupTowers.allFreeProPSchreier_holds p Q r ⟨h2, hP, h.1, tp a, fun P _ _ c α => by
    obtain ⟨u, ⟨u1, u2⟩, u3⟩ := h.2 P c α
    refine ⟨u.comp (⊤ : Subgroup Q).subtype, ⟨u1.comp_continuous continuous_subtype_val, congrFun u2⟩, fun v ⟨v1, v2⟩ => ?_⟩
    rw [← u3 (v.comp ((MonoidHom.id Q).codRestrict ⊤ fun _ => trivial)) ⟨v1.comp_continuous (continuous_id.subtype_mk _), funext v2⟩]
    rfl⟩
  exact ⟨s2, s1, a ⟨0, by omega⟩, a ⟨1, by omega⟩, fun e => n (by simpa [show ∀ i, t (a i) = _ from congrFun t2] using congrArg t e)⟩
end

end ProPGrothendieck.HigherDimensionalSources
