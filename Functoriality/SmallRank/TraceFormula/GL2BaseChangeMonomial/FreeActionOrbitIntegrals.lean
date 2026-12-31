import Functoriality.SmallRank.Statements.SimpleTraceFormula.SmoothRepresentations
import Functoriality.SmallRank.TraceFormula.GL2BaseChangeMonomial.Statement
import Functoriality.SmallRank.AutomorphicForms.GL2BaseChange.Defs
import Functoriality.SmallRank.PadicGroups.Iwahori.MinusculeOperators
import Functoriality.SmallRank.LFunctions.RankinSelbergLocal.LocalFunctionalEquation
section
open MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.FreeActionSection
structure Act (G Y : Type) [Group G] [TopologicalSpace G] [TopologicalSpace Y] where
  a : G → Y → Y
  a1 : ∀ p, a 1 p = p
  am : ∀ x y p, a y (a x p) = a (x * y) p
  ct : Continuous fun z : G × Y => a z.1 z.2
  R : Set Y
  IsOpenRegion : IsOpen R
  RegionInvariant : ∀ x p, p ∈ R → a x p ∈ R
  τ : Y → G
  τc : ContinuousOn τ R
  τa : ∀ x p, p ∈ R → τ (a x p) = τ p * x
variable {G Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace Y] (S : Act G Y)
def Act.H (x : G) : Y ≃ₜ Y where
  toFun := S.a x
  invFun := S.a x⁻¹
  left_inv p := by simp [S.am, S.a1]
  right_inv p := by simp [S.am, S.a1]
  continuous_toFun := S.ct.comp (continuous_const.prodMk continuous_id : Continuous fun p : Y => (x, p))
  continuous_invFun := S.ct.comp (continuous_const.prodMk continuous_id : Continuous fun p : Y => (x⁻¹, p))
theorem conj_small (lg : ∀ U ∈ 𝓝 (1 : G), ∃ J : Subgroup G, IsOpen (J : Set G) ∧ IsCompact (J : Set G) ∧ (J : Set G) ⊆ U)
    {V : Subgroup G} (hV : IsOpen (V : Set G)) {Ω : Set G} (hΩ : IsCompact Ω) :
    ∃ U : Subgroup G, IsOpen (U : Set G) ∧ IsCompact (U : Set G) ∧ U ≤ V ∧ ∀ y ∈ Ω, ∀ u ∈ U, y⁻¹ * u * y ∈ V := by
  have e : ∀ᶠ u in 𝓝 (1 : G), ∀ y ∈ Ω, y⁻¹ * u * y ∈ V :=
    hΩ.eventually_forall_of_forall_eventually fun y _ => by
      have c : Continuous fun z : G × G => z.2⁻¹ * z.1 * z.2 := by fun_prop
      exact (c.tendsto ((1 : G), y)).eventually (hV.mem_nhds (by simp [V.one_mem]))
  obtain ⟨U, o, c, s⟩ := lg _ (Filter.inter_mem e (hV.mem_nhds V.one_mem))
  exact ⟨U, o, c, fun u hu => (s hu).2, fun y hy u hu => (s hu).1 y hy⟩
theorem reps {U : Subgroup G} (hU : IsOpen (U : Set G)) {Ω : Set G} (hΩ : IsCompact Ω) :
    ∃ T : Finset G, (∀ y ∈ Ω, ∃ t ∈ T, y * t⁻¹ ∈ U) ∧ ∀ t ∈ T, ∀ t' ∈ T, t * t'⁻¹ ∈ U → t = t' := by
  obtain ⟨t0, -, h⟩ := hΩ.elim_nhds_subcover (fun y => {x | x * y⁻¹ ∈ U}) fun y _ => by
    have c : Continuous fun x : G => x * y⁻¹ := by fun_prop
    exact (c.tendsto y).eventually (hU.mem_nhds (by simp [U.one_mem]))
  let rep : G → G := fun y => Quotient.out (Quotient.mk (QuotientGroup.rightRel U) y)
  have r1 : ∀ y, y * (rep y)⁻¹ ∈ U := fun y => by
    have : (QuotientGroup.rightRel U) (rep y) y := Quotient.mk_out (s := QuotientGroup.rightRel U) y
    exact QuotientGroup.rightRel_apply.1 this
  refine ⟨t0.image rep, fun y hy => ?_, ?_⟩
  · obtain ⟨t, ht, hy'⟩ := Set.mem_iUnion₂.1 (h hy)
    refine ⟨rep t, Finset.mem_image_of_mem _ ht, ?_⟩
    have : y * (rep t)⁻¹ = (y * t⁻¹) * (t * (rep t)⁻¹) := by group
    rw [this]
    exact U.mul_mem hy' (r1 t)
  · intro t ht t' ht' e
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨y', -, rfl⟩ := Finset.mem_image.1 ht'
    have : Quotient.mk (QuotientGroup.rightRel U) (rep y') = Quotient.mk (QuotientGroup.rightRel U) (rep y) :=
      Quotient.sound (s := QuotientGroup.rightRel U) (QuotientGroup.rightRel_apply.2 e)
    have e1 : ∀ y, Quotient.mk (QuotientGroup.rightRel U) (rep y) = Quotient.mk (QuotientGroup.rightRel U) y :=
      fun y => Quotient.out_eq _
    rw [e1, e1] at this
    exact (congrArg Quotient.out this).symm
section main
variable [MeasurableSpace G] [BorelSpace G] [T2Space G]
theorem int_cosets (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {U : Subgroup G} (hU : IsOpen (U : Set G))
    (hc : IsCompact (U : Set G)) (T : Finset G) (f : G → ℂ) :
    ∫ x, ∑ t ∈ T, (if x * t⁻¹ ∈ U then 1 else 0) * f t ∂μ = (μ.real U : ℂ) * ∑ t ∈ T, f t := by
  let F : G → ℂ := (U : Set G).indicator fun _ => 1
  have eF : ∀ x, F x = if x ∈ U then 1 else 0 := fun x => by
    simp only [F, Set.indicator_apply, SetLike.mem_coe]
  have iF : Integrable F μ := (integrable_indicator_iff hU.measurableSet).2 (continuousOn_const.integrableOn_compact hc)
  have vF : ∫ x, F x ∂μ = (μ.real U : ℂ) := by
    rw [integral_indicator hU.measurableSet]
    simp
  have e : ∀ t, ∫ x, (if x * t⁻¹ ∈ U then 1 else 0) * f t ∂μ = (μ.real U : ℂ) * f t := fun t => by
    simp only [← eF]
    rw [integral_mul_const, integral_mul_right_eq_self F t⁻¹, vF]
  rw [integral_finsetSum, Finset.mul_sum]
  · exact Finset.sum_congr rfl fun t _ => e t
  · intro t _
    simp only [← eF]
    exact (iF.comp_mul_right t⁻¹).mul_const _
end main
end CyclicBaseChange.E.FreeActionSection
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
namespace FreeActionSection
open RowColumnOrbits (CyclicRowMatrix₂ RowMatrixUnit rowMatrix_act matrixPart_mk_eq rw_mk cl_mk mk_eta)
variable {K : Type} [Field K] [NumberField K] {j : ℕ} {v : Pl K}
instance isHaarMeasure_normalisedHaar : (hK v j).IsHaarMeasure :=
  (SymplecticTransfer.normalizedHaar_spec_of_isCompact_isOpen SymplecticTransfer.integralGLSubgroup_compact SymplecticTransfer.integralGLSubgroup_open ⟨1, one_mem _⟩).1
instance isMulRightInvariant_normalisedHaar : (hK v j).IsMulRightInvariant := SymplecticTransfer.haar_right_GL _
end FreeActionSection
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
namespace FreeActionSection
open RowColumnOrbits (CyclicRowMatrix₂ RowMatrixUnit rowMatrix_act matrixPart_mk_eq rw_mk cl_mk mk_eta inv_val val_inv)
variable {K : Type} [Field K] [NumberField K] {j n : ℕ} {v : Pl K}
section slice
variable {H Z : Type} [TopologicalSpace H] [TopologicalSpace Z]
theorem slice {w : H × Z → ℂ} (h : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ w) (h₀ : H) : ∀ᶠ a in 𝓝 h₀, ∀ z, w (a, z) = w (h₀, z) := by
  have c : IsCompact (Prod.snd '' tsupport w) := h.2.isCompact.image continuous_snd
  have e : ∀ᶠ a in 𝓝 h₀, ∀ z ∈ Prod.snd '' tsupport w, w (a, z) = w (h₀, z) :=
    c.eventually_forall_of_forall_eventually fun z _ => by
      have a1 := h.1.eventually_eq (h₀, z)
      have a2 := (h.1.comp_continuous (f := fun p : H × Z => (h₀, p.2)) (by fun_prop)).eventually_eq (h₀, z)
      filter_upwards [a1, a2] with p h1 h2
      exact h1.trans h2.symm
  filter_upwards [e] with a ha z
  by_cases hz : z ∈ Prod.snd '' tsupport w
  · exact ha z hz
  · have n : ∀ b, w (b, z) = 0 := fun b => image_eq_zero_of_notMem_tsupport fun m => hz ⟨_, m, rfl⟩
    rw [n, n]
end slice
abbrev LocalCoordinateSpace (v : Pl K) (j : ℕ) := Fin j → Fv K v
end FreeActionSection
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.DescentPointSupport
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open FreeActionSection
open RegularOrbitalIntegrals (matrixPart_mk rw_mk cl_mk mk_eta x_ext d1_act d2_act d1_borderedPoint d2_borderedPoint)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂)
variable {K : Type} [Field K] [NumberField K] {j : ℕ} {v : Pl K}
theorem oe : IsOpenEmbedding (Units.val : (Fv K v)ˣ → Fv K v) := by
  refine ⟨Units.isEmbedding_val₀, ?_⟩
  have : Set.range (Units.val : (Fv K v)ˣ → Fv K v) = {0}ᶜ := by
    ext x; exact ⟨by rintro ⟨u, rfl⟩; exact u.ne_zero, fun h => ⟨Units.mk0 x h, rfl⟩⟩
  rw [this]; exact isOpen_compl_singleton
instance : LocallyCompactSpace (Fv K v)ˣ := oe.locallyCompactSpace
instance : TotallyDisconnectedSpace (Fv K v)ˣ := ⟨fun s _ hs a ha b hb => Units.ext
  (isTotallyDisconnected_of_totallyDisconnectedSpace (Units.val '' s) (Units.val '' s) subset_rfl
    (hs.image _ Units.continuous_val.continuousOn) ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)⟩
end CyclicBaseChange.E.DescentPointSupport
end
end
