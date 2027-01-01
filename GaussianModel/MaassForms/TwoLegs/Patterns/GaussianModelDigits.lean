import GaussianModel.Foundations.Motives.Readings.Values.Approximation
import GaussianModel.Foundations.Motives.Readings.Values.Entropy

noncomputable section
namespace Maass.Legs.Patterns
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.Motives.Readings.Values Filter Topology Finset MeasureTheory ProbabilityTheory
open scoped Classical
variable {L : Lin} [World L] {I A : Type} {ε : ℝ}

def tail (t : ℝ) : ℝ := (gaussianReal 0 1).real (.Ici t)

theorem tail_sub {s t : ℝ} (l : s ≤ t) : tail s - tail t = (gaussianReal 0 1).real (.Ico s t) := by
  rw [tail, tail, ← measureReal_sdiff (Set.Ici_subset_Ici.2 l) measurableSet_Ici, Set.Ici_sdiff_Ici]

theorem tail_strictAnti : StrictAnti tail := fun s t l => sub_pos.1 <| tail_sub l.le ▸ ENNReal.toReal_pos
  (fun h => by simpa [l.not_ge] using gaussianReal_absolutelyContinuous' 0 one_ne_zero h) (measure_ne_top _ _)

theorem tail_eq (t) : tail t = ∫ x in .Ici t, gaussianPDFReal 0 1 x := by
  rw [tail, Measure.real, gaussianReal_apply_eq_integral _ one_ne_zero, ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg 0 1))]

@[fun_prop] theorem continuous_tail : Continuous tail := by
  have i := integrable_gaussianPDFReal 0 1
  refine ((continuous_const (y := tail 0)).sub (i.continuous_primitive 0)).congr fun t => ?_
  simp [tail_eq, ← intervalIntegral.integral_Ici_sub_Ici' i.integrableOn i.integrableOn]

theorem exc_le_chebyshev (y z : L.SubspaceFlag) {s t : ℝ} (l : t < s) : exc (y s) (z t) ≤ (d2 y z / (s - t)) ^ 2 := by
  have := sub_pos.2 l
  rw [div_pow, le_div_iff₀' (by positivity), ← joint_real_eq_excess, d2_sq_eq_integral]
  refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => sq_nonneg _) ((memLp_fst y z).sub (memLp_snd y z)).integrable_sq ((s - t) ^ 2))
  exact mul_le_mul_of_nonneg_left (measureReal_mono fun p h => pow_le_pow_left₀ this.le (sub_le_sub h.1 h.2.le) 2) (sq_nonneg _)

theorem dist_step_le (y z : L.SubspaceFlag) {h : ℝ} (p : 0 < h) : dist (y 0) (z 0) ≤ rk (y (-h)) - rk (y h) + 2 * (d2 y z / h) ^ 2 := by
  have a := exc_le_chebyshev y z p
  have b := exc_le_chebyshev z y (neg_lt_zero.2 p)
  rw [sub_zero] at a; rw [zero_sub, neg_neg, d2_comm] at b
  linarith [dist_eq_excess_add_excess (y 0) (z 0), excess_triangle₄ (y 0) (y h) (z 0), excess_triangle₄ (z 0) (y (-h)) (y 0), excess_of_ge₂ (y.antitone p.le),
    excess_of_ge₂ (y.antitone (neg_nonpos.2 p.le))]

variable (I) in
structure Split where
  (S T : Finset I)
  disjoint : Disjoint S T
  card : #T = 3 * #S

variable (I) in
abbrev long : Filter (Split I) := comap (fun p => #p.S) atTop

variable (L I A) in
structure Gaussian extends Lists L I A where
  site : I ↪ Site
  on (T : Finset I) (t) : On (site '' ↑T) (value T t)
  neutral (T t) : Neutral (value T t)
  law (t) : Tendsto (fun T => rk (value T (t * √(#T)))) (comap Finset.card atTop) (𝓝 (tail t))
  add : Tendsto (fun p => d2 (value (p.S ∪ p.T)) (value p.S + value p.T) / √(#(p.S ∪ p.T))) (long I) (𝓝 0)

namespace Gaussian
variable (V : Gaussian L I A)

theorem indep {S T : Finset I} (d : Disjoint S T) (s t) : GaussianFoundations.Indep (V.value S s) (V.value T t) :=
  On.indep (V.on S s) (V.on T t) (by simpa [Set.disjoint_image_iff V.site.injective])

end Gaussian
end Maass.Legs.Patterns
