import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.ShearAverage.Defs
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Adeles

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory Matrix
open scoped Pointwise
set_option linter.unusedSectionVars false

variable {k : Type} [Field k] [NumberField k] [IsImaginaryQuadratic k] {n r m p₀ : ℕ} {ψ : AddChar (Adele k) Circle}
  {F W W' : G k n → ℂ} {y : ℝ}

namespace Sharp

variable (k) in
abbrev Mat (m r : ℕ) := Fin m → Fin r → Adele k

instance : (volume : Measure (Fin r → Adele k)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
instance : (volume : Measure (Mat k m r)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _

def ofRat : (Fin m → Fin r → k) →+ Mat k m r := ((principal k).toAddMonoidHom.compLeft _).compLeft _

@[simp] theorem ofRat_apply (η : Fin m → Fin r → k) (i j) : ofRat η i j = principal k (η i j) := rfl

variable (k) in
theorem adeleCell_spec : MeasurableSet (adeleCell k) ∧ IsCompact (closure (adeleCell k)) ∧
    ∀ x, ∃! a : k, principal k a + x ∈ adeleCell k := by
  refine Classical.epsilon_spec (p := fun s : Set (Adele k) => MeasurableSet s ∧ IsCompact (closure s) ∧
    ∀ x, ∃! a : k, principal k a + x ∈ s) ?_
  let I : Set (realAdeles k) := {x | IsInt x.1 ∧ x.1.1.re ∈ Set.Ico 0 1}
  have hI : MeasurableSet I := measurable_subtype_coe (isClopen_isInt.1.measurableSet.inter
    ((Complex.measurable_re.comp measurable_fst) measurableSet_Ico))
  have hJ : IsCompact ((↑) ⁻¹' {x : Adele k | IsInt x ∧ ‖x.1‖ ≤ 1} : Set (realAdeles k)) :=
    isClosed_realAdeles.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_box 1)
  have sub : I ⊆ (↑) ⁻¹' {x : Adele k | IsInt x ∧ ‖x.1‖ ≤ 1} := fun x hx => ⟨hx.1, by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simpa [(mem_realAdeles_iff.1 x.2).1, abs_of_nonneg hx.2.1] using hx.2.2.le⟩
  let ι (a : ℚ) : realAdeles k := ⟨_, ratCast_mem_realAdeles a⟩
  have one (x : realAdeles k) : ∃! a : ℚ, ι a + x ∈ I := by
    refine ((Equiv.neg ℚ).existsUnique_congr fun a => ?_).2 (existsUnique_rat x.2)
    simp [I, ι, add_comm]
  have two (a b : ℚ) : coords k (principal k (a + b * (intGen k : k))) = (ι a, ι b) := by
    rw [← ContinuousLinearEquiv.eq_symm_apply, coords_symm_apply, map_add, map_mul]
  refine ⟨coords k ⁻¹' I ×ˢ I, ((continuous_fst.comp (coords k).continuous).measurable hI).inter
    ((continuous_snd.comp (coords k).continuous).measurable hI),
    ((coords k).toHomeomorph.isCompact_preimage.2 (hJ.prod hJ)).closure_of_subset fun x hx => ⟨sub hx.1, sub hx.2⟩, fun x => ?_⟩
  obtain ⟨a, ha, ua⟩ := one (coords k x).1
  obtain ⟨b, hb, ub⟩ := one (coords k x).2
  refine ⟨a + b * (intGen k : k), ?_, fun c hc => ?_⟩
  · show coords k _ ∈ I ×ˢ I
    rw [map_add (coords k), two]
    exact ⟨ha, hb⟩
  · obtain ⟨a', b', rfl⟩ := exists_rat_coords c
    change coords k _ ∈ I ×ˢ I at hc
    rw [map_add (coords k), two] at hc
    rw [ua a' hc.1, ub b' hc.2]

variable (k) in
def cell (m r : ℕ) : Set (Mat k m r) := {y | ∀ i j, y i j ∈ adeleCell k}

theorem measurableSet_cell : MeasurableSet (cell k m r) := by
  convert MeasurableSet.univ_pi fun _ : Fin m => MeasurableSet.univ_pi fun _ : Fin r => (adeleCell_spec k).1
  ext; simp [cell]

theorem isCompact_closure_cell : IsCompact (closure (cell k m r)) :=
  (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => (adeleCell_spec k).2.1).closure_of_subset
    fun _ h i _ j _ => subset_closure (h i j)

instance : Countable (ofRat : _ →+ Mat k m r).range :=
  have := countable_field k
  (AddMonoidHom.rangeRestrict_surjective _).countable

theorem isFundamental_cell : IsAddFundamentalDomain (ofRat : _ →+ Mat k m r).range (cell k m r) := by
  refine .mk' measurableSet_cell.nullMeasurableSet fun x => ?_
  choose a ha ua using fun i j => (adeleCell_spec k).2.2 (x i j)
  refine ⟨⟨ofRat a, a, rfl⟩, ha, ?_⟩
  rintro ⟨_, b, rfl⟩ h
  exact Subtype.ext (congrArg ofRat (funext₂ fun i j => ua i j _ (h i j)))

theorem volume_cell_ne_zero : volume (cell k m r) ≠ 0 := isFundamental_cell.measure_ne_zero
  (Measure.measure_univ_ne_zero.1 (isOpen_univ.measure_ne_zero _ ⟨0, trivial⟩))

theorem volume_cell_ne_top : volume (cell k m r) ≠ ⊤ :=
  ((measure_mono subset_closure).trans_lt isCompact_closure_cell.measure_lt_top).ne

end Sharp
open Sharp

instance : IsProbabilityMeasure (cellMeasure k m r) :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite volume_cell_ne_zero volume_cell_ne_top

end AutomorphicGLn.Family
