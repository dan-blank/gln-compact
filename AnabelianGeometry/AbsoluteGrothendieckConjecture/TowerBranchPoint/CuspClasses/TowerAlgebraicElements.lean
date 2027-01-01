import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.CuspClasses.CuspClassLemmas
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.BranchResidues.SameClass
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.PointsAgree
import AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.LinearSystems

namespace AbsoluteGrothendieck.W82.Eg
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology
open AbsoluteGrothendieck.TowerFormsPoints.KY AbsoluteGrothendieck.TowerFormsPoints.S8
open scoped IntermediateField
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

theorem map_mem_of_isIntegral_of_integrallyClosed {E K Ω : Type} [Field E] [Field K] [Field Ω] [Algebra E K] (φ : K →+* Ω) (S : Subfield Ω)
    (hS : ∀ s, IsIntegral S s → s ∈ S) (h : ∀ e : E, φ (algebraMap E K e) ∈ S) {a : K} (ha : IsIntegral E a) :
    φ a ∈ S := by
  let ψ : E →+* S := (φ.comp (algebraMap E K)).codRestrict S h
  obtain ⟨q, q1, q2⟩ := ha
  refine hS _ ⟨q.map ψ, q1.map ψ, ?_⟩
  rw [Polynomial.eval₂_map]
  have := congrArg φ q2
  rw [Polynomial.hom_eval₂, map_zero] at this
  exact this

theorem algebraicClosure_closed_and_mem_iff {Ω : Type} [Field Ω] (K : Subfield Ω) :
    (∀ s, IsIntegral (algebraicClosure K Ω).toSubfield s → s ∈ (algebraicClosure K Ω).toSubfield) ∧
    ∀ s, s ∈ (algebraicClosure K Ω).toSubfield ↔ isAlgebraicOverSubfield K s := by
  refine ⟨fun s hs => mem_algebraicClosure_iff'.mpr (isIntegral_trans (A := algebraicClosure K Ω) _ hs), fun s => ?_⟩
  change s ∈ algebraicClosure K Ω ↔ _
  rw [mem_algebraicClosure_iff]
  constructor
  · rintro ⟨q, h0, h1⟩
    refine ⟨q.map K.subtype, by simpa using h0, fun n => by simp, ?_⟩
    rw [Polynomial.eval_map]
    exact h1
  · rintro ⟨q, h0, h1, h2⟩
    obtain ⟨q', rfl⟩ := (Polynomial.mem_lifts (f := K.subtype) q).mp
      ((Polynomial.lifts_iff_coeff_lifts _).mpr fun n => ⟨⟨_, h1 n⟩, rfl⟩)
    exact ⟨q', fun h3 => h0 (by rw [h3, Polynomial.map_zero]), by rwa [Polynomial.eval_map] at h2⟩

end
end AbsoluteGrothendieck.W82.Eg
