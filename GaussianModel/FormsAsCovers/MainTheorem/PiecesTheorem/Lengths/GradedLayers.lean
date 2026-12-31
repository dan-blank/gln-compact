import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lengths.RankOnLayer
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lengths.LengthMeasure
import GaussianModel.FormsAsCovers.SheavesAsTuples.GradingAction
import GaussianModel.FormsAsCovers.NearClass.Diagonal.Jets
noncomputable section
namespace FormsAsCovers.Summit.Prime.Banded
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Residues Lin.Sub MeasureTheory Filter Topology Finset
open GaussianFoundations.TestsBoundedBy (even odd spare)
open GaussianFoundations.Galois (SubField)
open Grand.Volume (Exact)
open scoped NNReal
variable {Ω L : Lin} [Tensor Ω] [Complete Ω] [Products Ω] [Tensor L] [Complete L] [Products L] {k : SubField Ω} [Exact k] {Z G : Type} [MetricSpace Z] [CompactSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [Group G] [TopologicalSpace G] [MulAction G Z] {B : Banded k Z G} {r ε : ℝ} {m n b : ℕ} {δ : ℝ≥0} {M : B.Rep L} {S : Set Site}

theorem exists_odd {α : Type} [MulAction Laurent.Sym α] [Nominal α] (x : α) (c : S.Countable) : ∃ g : Laurent.Sym, (∀ s ∈ S, g s = s) ∧ Lies (.range odd ∪ S) (g • x) :=
  let ⟨_, t, l⟩ := exists_lies x
  (Near.Diagonal.exists_into c t (Set.subset_union_right (s := .range odd)) fun f => Set.not_countable_univ (α := Site) <| by
    simpa using ((f.countable.union c).mono (s₁ := .range odd) (by simp)).preimage odd.injective).imp fun g h => ⟨h.1, (l.image g).mono h.2⟩

theorem excess_img_add_le {a : Op L} {X Y U : L.Sub Unit} (h : Keeps a Y) (p : X ≤ Y) (q : Y ≤ U) : exc (img a U) Y + exc (img a Y) X ≤ exc (img a U) X := by
  have := excess_mono₃ (le_inf (img_mono (a := a) q) h) (inf_le_right (a := img a U) (b := X))
  rw [excess_of_ge₂ (inf_le_inf_left _ p)] at this
  linarith [excess_eq_rank_sub_rank_inf₂ (img a U) Y, excess_eq_rank_sub_rank_inf₂ (img a U) X]

theorem exists_odd_grading {A P} {X : ℕ → L.Sub Unit} (mono : Monotone X) (zero : X 0 = ⊥) (last : ∀ l, n ≤ l → X l = P) (lies : ∀ l, On (.range odd ∪ S) (X l))
    (keeps : ∀ l, ∀ a ∈ A, Keeps a (X l)) : ∃ F : Grading A P, F.n = n ∧ (∀ l, F.step l = X l) ∧ ∀ i, Lies (.range odd ∪ S) (F.e i) := by
  obtain ⟨F, e, step⟩ := exists_grading mono zero last keeps
  choose T sub c fix using lies
  obtain ⟨g, f, l⟩ := exists_odd F.e (Set.countable_iUnion c)
  have eq (l) : (∑ i ∈ range l, g • F.e i).range = X l := by
    rw [← smul_sum, Op.range_smul, ← Grading.step, step]; exact fix _ g fun s m => f s (Set.mem_iUnion.2 ⟨_, m⟩)
  exact ⟨⟨n, (g • F.e ·), F.orth.map (MulSemiringAction.toRingHom _ _ g), fun l => by simp [F.zero (e ▸ l)], by simp [eq, last], by simpa only [eq]⟩, rfl, eq,
    fun i => (l.apply i).mono (by simpa)⟩

def graded (ρ : B.ring →+* Op L) (m b : ℕ) (x : B.ring) : ℝ := ∑ j ∈ range (m / (b + 1) + 1), rankAt ρ (j * (b + 1)) (b + 1) x

namespace Below
variable (h : B.Below r m (‖M.ρ ·‖))
include h

theorem lies_tail (t) : On (.range odd) (tail M.ρ t) := by
  simpa using (on_even_iff (X := tail M.ρ t) Set.countable_empty).2 fun g _ => tendsto_nhds_unique
    ((((perm (spare g)).isometry.continuous.tendsto _).comp (h.tendsto t)).congr fun u => by simp [M.smul]) ((h.tendsto t).comp (tendsto_smul_localEquations fun _ => g))

end Below

@[simps] def Rep.twist (M : B.Rep L) (g : G) : B.Rep L :=
  ⟨M.ρ.comp (B.conj g), fun s x => (congrArg M.ρ (Subtype.ext ((B.act g).map_smul' s x))).trans (M.smul s _)⟩

variable [ContinuousSMul G Z]

namespace Below
variable (h : B.Below r m (‖M.ρ ·‖)) (g : G)
include h

theorem twist : B.Below r m (‖(M.twist g).ρ ·‖) := fun x => depth_conj m g x ▸ h (B.conj g x)

theorem tail_twist : tail (M.twist g).ρ = tail M.ρ := funext fun t => let ⟨_, a, b⟩ := B.exists_seq_tendsto_localEquations g t
  tendsto_nhds_unique (((h.twist g).tendsto t).comp a) ((h.tendsto t).comp b)

theorem integral_twist (f : Z → ℝ) : integral (B.length (‖(M.twist g).ρ ·‖)) f = integral (B.length (‖M.ρ ·‖)) (f <| g⁻¹ • ·) := by
  have e := (Homeomorph.smul (α := Z) g⁻¹).measurableEmbedding
  rw [(h.twist g).isLength.unique (h.twist g) (ℓ' := .map (Homeomorph.smul g⁻¹) (B.length (‖M.ρ ·‖))) ⟨⟨by simp [Measure.map_apply e.measurable]⟩, fun x => ?_⟩, e.integral_map]
  · rfl
  exact (e.integral_map _).trans_le (le_of_eq_of_le (congrArg _ (funext fun σ => by simpa using! (B.res_act g (g⁻¹ • σ) x).symm)) (h.isLength.le (B.conj g x)))

end Below

end FormsAsCovers.Summit.Prime.Banded
