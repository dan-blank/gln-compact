import GaussianModel.SteinbergRankThree.Labels.RescaledLimit.OperatorLimits
import Mathlib.MeasureTheory.Measure.SeparableMeasure

namespace SteinbergRankThree.Limit
open GaussianFoundations RankTwoForms Filter MeasureTheory MeasurableSpace
open scoped symmDiff

variable {H : Type} [MeasurableSpace H] {μ : Measure H} [IsZeroOrProbabilityMeasure μ]

section
variable {K : Lin} [Tensor K] [ValuedField K] {e : Set H → Bop K} {Y Z : Set H}

variable [CountablyGenerated H]

variable (H) in
def basicSets : Set (Set H) := generateSetAlgebra (countableGeneratingSet H)

instance : Countable (basicSets H) := countable_generateSetAlgebra countable_countableGeneratingSet

instance : Inhabited (basicSets H) := ⟨∅, isSetAlgebra_generateSetAlgebra.empty_mem⟩

end

variable [Datum] {I : Type} {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {θ : I → ℝ} {V : ValuedProd 𝒰 K θ}

theorem Scaled.exists_cut (v : Scaled V) {S : Set Site} (s : S.Countable) {e : ∀ i, Set H → Bop (K i)}
    (h : ∀ᶠ i in 𝒰, IsCut Bop.rank μ (e i) ∧ ∀ Z, (e i Z).On S ∧ ‖e i Z‖ ≤ 1) :
    ∃ f : Set H → Bop V.K, IsCut Bop.rank μ f ∧ ∀ Z, HasOperatorLimit₂ V (fun i => (e i Z).val) (f Z).val ∧ (f Z).On S ∧ ‖f Z‖ ≤ 1 := by
  have o (Z) : ∀ᶠ i in 𝒰, (e i Z).On S := h.mono fun _ h => (h.2 Z).1
  choose b t d using fun Z => v.exists_to (r := 0) s (o Z) fun ε p => h.mono fun i h => by
    rw [zero_mul]; exact Divisible.near (Bop.norm_le_one_iff.1 (h.2 Z).2) p
  let f Z := Bop.mk _ ⟨0, d Z⟩
  have univ : f .univ = 1 := Bop.ext ((t _).unique .one (h.mono fun i h => by simp [h.1.univ]))
  have union {Y Z} (y : MeasurableSet Y) (z : MeasurableSet Z) (d : Disjoint Y Z) : f (Y ∪ Z) = f Y + f Z :=
    Bop.ext ((t _).unique ((t Y).add (t Z)) (h.mono fun i h => by simp [h.1.union y z d]))
  have le {Z} (z : MeasurableSet Z) : (f Z).rank ≤ μ.real Z := (t Z).rk_le (h.mono fun i h => (h.1.rank_eq z).le)
  refine ⟨f, ⟨univ, fun y z => Bop.ext ((t _).unique ((t _).mul (t _)) (h.mono fun i h => by simp [h.1.inter y z])), union, fun {Z} z => ?_⟩,
    fun Z => ⟨t Z, (t Z).on (o Z), Bop.norm_le_one_iff.2 (d Z)⟩⟩
  have := Bop.rank_add_le (f Z) (f Zᶜ)
  rw [← union z z.compl disjoint_compl_right, Set.union_compl_self, univ, Bop.rank_one] at this
  linarith [le z, le z.compl, measureReal_add_measureReal_compl (μ := μ) z, measureReal_le_one (μ := μ) (s := .univ)]

end SteinbergRankThree.Limit
