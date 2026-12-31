import Mathlib
import Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.HeckeSums
import Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Functoriality.SmallRank.Statements.CuspForms.FunctionForm
section
open MeasureTheory
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
namespace LatticeQuotientHaarMeasure
variable {X Q : Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X]
  [AddCommGroup Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q] [MeasurableSpace Q] [BorelSpace Q]
  {e : X →+ Q} {P : AddSubgroup X} [Countable P] {μ : Measure X} [μ.IsAddHaarMeasure] {D : Set X}

def RestrictedPushforward (e : X →+ Q) (μ : Measure X) (D : Set X) : Measure Q := (μ.restrict D).map e

theorem pushforwardRestrict_apply (he : Continuous e) {S : Set Q} (hS : MeasurableSet S) : RestrictedPushforward e μ D S = μ (e ⁻¹' S ∩ D) := by
  rw [RestrictedPushforward, Measure.map_apply he.measurable hS, Measure.restrict_apply (he.measurable hS)]

theorem pre_inv (hP : ∀ p ∈ P, e p = 0) (S : Set Q) (p : P) :
    (fun x => p +ᵥ x) ⁻¹' (e ⁻¹' S) = e ⁻¹' S := by
  ext x
  show e (p.1 + x) ∈ S ↔ e x ∈ S
  rw [map_add, hP _ p.2, zero_add]

theorem pushforwardRestrict_preimage_add (he : Continuous e) (hP : ∀ p ∈ P, e p = 0) (hD : IsAddFundamentalDomain P D μ) (b : X)
    {S : Set Q} (hS : MeasurableSet S) : RestrictedPushforward e μ D ((fun y => e b + y) ⁻¹' S) = RestrictedPushforward e μ D S := by
  have hm : MeasurableSet ((fun y => e b + y) ⁻¹' S) := (measurable_const_add _) hS
  rw [pushforwardRestrict_apply he hm, pushforwardRestrict_apply he hS]
  have hD' : IsAddFundamentalDomain P ((fun x => -b + x) ⁻¹' D) μ :=
    hD.preimage_of_equiv (e := id) (measurePreserving_add_left μ (-b)).quasiMeasurePreserving
      Function.bijective_id fun g x => add_left_comm _ _ _
  have e1 : e ⁻¹' ((fun y => e b + y) ⁻¹' S) ∩ D = (fun x => b + x) ⁻¹' (e ⁻¹' S ∩ (fun x => -b + x) ⁻¹' D) := by
    ext x
    simp [map_add]
  rw [e1, measure_preimage_add μ b]
  exact hD'.measure_set_eq hD (he.measurable hS) (pre_inv hP S)

theorem restrictedPushforward_isAddHaarMeasure (he : Continuous e) (hs : Function.Surjective e) (hP : ∀ p ∈ P, e p = 0)
    (hD : IsAddFundamentalDomain P D μ) (h1 : μ D < ⊤) : (RestrictedPushforward e μ D).IsAddHaarMeasure := by
  have fin : IsFiniteMeasure (RestrictedPushforward e μ D) := ⟨by
    rw [pushforwardRestrict_apply he MeasurableSet.univ]
    simpa using h1⟩
  have li : (RestrictedPushforward e μ D).IsAddLeftInvariant := ⟨fun g => by
    obtain ⟨b, rfl⟩ := hs g
    ext S hS
    rw [Measure.map_apply (measurable_const_add _) hS]
    exact pushforwardRestrict_preimage_add he hP hD b hS⟩
  have op : (RestrictedPushforward e μ D).IsOpenPosMeasure := ⟨fun U hU hne h0 => by
    rw [pushforwardRestrict_apply he hU.measurableSet] at h0
    have h2 := hD.measure_zero_of_invariant (e ⁻¹' U) (fun g => by
      ext x
      rw [Set.mem_vadd_set_iff_neg_vadd_mem]
      show e (-g.1 + x) ∈ U ↔ e x ∈ U
      rw [map_add, map_neg, hP _ g.2, neg_zero, zero_add]) h0
    exact ((hU.preimage he).measure_pos μ (hne.preimage hs)).ne' h2⟩
  exact {}

theorem integral_pushforwardRestrict (he : Continuous e) {f : Q → ℂ} (hf : Continuous f) :
    ∫ y, f y ∂(RestrictedPushforward e μ D) = ∫ x in D, f (e x) ∂μ :=
  integral_map he.aemeasurable hf.aestronglyMeasurable

end LatticeQuotientHaarMeasure
end RamanujanSelberg
end
end
