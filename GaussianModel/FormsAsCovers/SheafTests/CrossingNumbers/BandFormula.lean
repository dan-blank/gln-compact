import GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.ChainFormula
import GaussianModel.FormsAsCovers.SheafTests.GlobalAtlas.BandTests
import GaussianModel.FormsAsCovers.ShtukaGraph.Bands.GraphOrders

noncomputable section
namespace FormsAsCovers.Tests.Global
open Filter Topology Space Grand Grand.𝔸 Grand.Limit FormsAsCovers.Tube NumberField IsDedekindDomain
open FormsAsCovers.Graph (graph band IsChains step)
open MvPolynomial (X)
open scoped ContDiff
variable {n m N j : ℕ} {P : Type} [Divisors P] {S : Set P} {c : P → Chain n} {d : P → Chain m} [HasField n]
  [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] {ψ ψ' : ℝ → ℝ} {σ : ℝ}

namespace Charts
variable {τ : P → ℝ → ℝ} (K : Charts S c τ N)

def xi (o : frames n) : S → ℝ := (K.convex o ⟨0, two_pos.trans_le (K.patch o).two_le⟩).choose

omit [NeZero N] in
theorem xi_null (o i j) : X (K.xi o) - X ((K.patch o).a i) ∈ (space S).null ((K.patch o).piece i j) := by
  obtain ⟨r, (cv : K.xi o ∈ _), (eq : Set.EqOn _ (K.xi o) _)⟩ : ∃ r, K.xi o ∈ (space S).Convex ∧
    Set.EqOn (fun p => left (K.sees o p) r) (K.xi o) {p | 0 < (K.patch o).e p} := ⟨_, (K.convex o _).choose_spec⟩
  refine (K.patch o).isLabel.null .const (fun p _ => (K.patch o).piece_le i j p) fun x => ?_
  obtain ⟨U, u, v, dv, h⟩ := (K.eventually_flat o (C := fun _ => True) (u := fun c => left c r - left c i) x fun _ U =>
    (U.flat_age (t := (coords n).vec (Pi.single r 1)) (t' := (coords n).vec (Pi.single i 1)) (by simp) (by simp)).mono
      fun _ h Z g n _ => h Z g n).exists_mem_of_smallSets
  obtain ⟨z, e⟩ := h (((K.patch o).label ⁻¹' U).indicator ((K.patch o).piece i j)) fun p q =>
    ⟨(indicator_pos.1 q).2.trans_le ((K.patch o).piece_le i j p), (indicator_pos.1 q).1, trivial⟩
  refine ⟨U, u, ?_⟩
  rw [Space.mem_null, map_sub, mk_X, mk_X, ← cls_sub (mem_div cv) ((K.patch o).left.div i), ← cls_eq_zero.2 z]
  refine cls_congr (fun p q => ?_) (sub_mem (mem_div cv) ((K.patch o).left.div i)) dv
  have l := ((K.patch o).piece_pos.1 (indicator_pos.1 q).2).1
  have pos := ((K.patch o).left.nonneg i p).trans_lt l
  have min {a b c : ℝ} (e : a = min b c) (l : a < b) : a = c := by clear * - e l; grind
  rw [e p q, Pi.sub_apply, ← eq pos, min ((K.isChart o).a pos i) l]

open scoped Matrix.Norms.Operator in
theorem smooth_profile (s : ContDiff ℝ 1 ψ) : ψ ∘ spot ∈ K.atlas.smooth := fun o => by
  obtain ⟨C, cpt, mem⟩ := (K.patch o).isLabel.compact
  have det : ContDiff ℝ 1 fun l : Flat.Label n => (Matrix.of l).transpose.det := by
    simp only [Matrix.det_apply', Matrix.transpose_apply, Matrix.of_apply]; fun_prop
  obtain ⟨_, l⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (f := fun l : Flat.Label n => ψ (spot (span N o.1) + -Real.log (Matrix.of l).transpose.det))
    (cpt.inter_right (isClosed_le (continuous_columns.sub (continuous_const (y := 1))).norm (continuous_const (y := 20⁻¹)))) fun x m => by
      have : IsUnit (Matrix.of x).transpose := by
        simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one (x := 1 - (Matrix.of x).transpose) (by rw [norm_sub_rev]; exact lt_of_le_of_lt m.2 (by norm_num))
      obtain ⟨K, t, u, l⟩ := (s.contDiffAt.comp x ((contDiffAt_const (c := spot (span N o.1))).add
        (det.contDiffAt.log ((Matrix.isUnit_iff_isUnit_det _).1 this).ne_zero).neg)).exists_lipschitzOnWith
      exact ⟨K, t, mem_nhdsWithin_of_mem_nhds u, l⟩
  obtain ⟨w, l, e⟩ := l.extend_real
  refine ⟨.mk w l.locallyLipschitz, fun p q => (e ⟨mem p q, ((K.isChart o).frame q ▸ ((K.isChart o).near q).trans K.small :)⟩).symm.trans (congrArg ψ ?_)⟩
  rw [← (K.isChart o).frame q, ← Real.log_abs]
  exact (spot_mul (y := (_, 1))).symm

end Charts

variable [HasField m] [Graph.RankOne m] [Graph.IsGauss (Fld m)] [IsPrincipalIdealRing (𝓞 (Fld m))] {v : HeightOneSpectrum (𝓞 (Fld n))}

variable (S c v) in
def fibre : S → ℝ := fun p => (c p).zFin v * step v

variable (S c d v N) in
structure AtPrime : Prop where
  chains : IsChains c
  dets : IsChains d
  finite : ∀ p ∈ S, (c p).z = 0 ∧ ((d p).z = 0 ∨ (d p).mirror.z = 0)
  tropical : ∀ p ∈ S, Tropical (c p) (graph (d p))
  legs : ∃ w, step w = step v ∧ ∀ p ∈ S, (d p).zFin w = (c p).zFin v ∧ (d p).fieldMirror.zFin w = (c p).fieldMirror.zFin v
  level : (N : 𝓞 (Fld n)) ∉ v.asIdeal

namespace AtPrime
variable (h : AtPrime N S c d v) {p : S} {x : Frame n}
include h
set_option linter.unusedSectionVars false

theorem mass (ne : graph (d p) σ ≠ 0) : min (fibre S c v p) (Real.exp (-σ) * ((c p).fieldMirror.zFin v * step v)) ≤ graph (d p) σ ∧
    (min (fibre S c v p) (Real.exp (-σ) * ((c p).fieldMirror.zFin v * step v)) < graph (d p) σ → Real.exp (-σ) * ((c p).fieldMirror.zFin v * step v) = fibre S c v p) := by
  obtain ⟨w, s, e⟩ := h.legs
  simpa only [s, e p p.2, fibre] using Graph.GraphBandOrders.graph_mass (h.dets.fixed p) ne w

theorem duration_le (m : x ∈ frames n) (s : Stays (look (view (c p) 1) x)) : duration (look (view (c p) 1) x) ≤ graph (d p) (spot (span N x)) := by
  rw [← view_toGL] at s ⊢
  obtain ⟨i, l⟩ := (h.tropical p p.2 _ m s).le
  rw [spot_span, ← position_toGL]
  exact (le_add_of_le_of_nonneg (le_add_of_nonneg_right (s.age_nonneg _)) (s.mirror.age_nonneg _)).trans l

theorem deep (q : 0 < fibre S c v p) (m : x ∈ frames n) (s : Stays (look (view (c p) 1) x)) (l : fibre S c v p < duration (look (view (c p) 1) x))
    (ne : graph (d p) σ ≠ 0) (lt : σ < spot (span N x)) : graph (d p) σ = fibre S c v p := by
  obtain ⟨a, b, o, -, -, e⟩ := Graph.GraphBandOrders.exists_generator v
  have f := h.chains.fixed p
  rw [← view_toGL] at s l
  have fin := s.sharp_view
  have eq := s.fieldAnomaly_mirror f m o (inf_le_left.trans_lt ((e f fin.1).trans_lt l))
  rw [e f fin.1, e f.isFixed_fieldMirror (by simpa using fin.2), ← fibre] at eq
  rw [spot_span, ← position_toGL, position, lt_neg, Real.log_lt_iff_lt_exp (absDet_pos _)] at lt
  have := mul_lt_mul_of_pos_right lt (pos_of_mul_pos_right (eq ▸ q) (absDet_pos (Frame.toGL x)).le)
  have k := h.mass ne
  rw [eq] at this
  rw [min_eq_left this.le] at k
  exact (not_lt.1 fun l => this.ne' (k.2 l)).antisymm k.1

theorem isGood : ∃ ϖ, v.asIdeal = .span {ϖ} ∧ IsGood N c (fun p => graph (d p)) ϖ (fibre S c v) (step v) := by
  obtain ⟨a, b, o, prime, span, e⟩ := Graph.GraphBandOrders.exists_generator v
  have val (p : S) : (c p).fieldAnomaly b = fibre S c v p := e (h.chains.fixed p) (h.finite p p.2).1
  have unit : (fun p => (c p).fieldAnomaly b) ∈ units P := h.chains.unit _
  refine ⟨a, span, prime, by simp [step, span], Real.log_le_log two_pos (mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v), (h.chains.fixed ·), ⟨b, o, val⟩,
    fun p => mul_nonneg (Chain.zFin_nonneg ..) (Graph.GraphBandOrders.step_pos (v := v)).le, ⟨⟨_, Divisors.unit_mem unit, funext fun p => (val p).symm⟩,
    _, Divisors.unit_mem (neg_mem unit), funext fun p => congrArg Neg.neg (val p).symm⟩, fun p q => ?_, fun p q x m y m' s l s' lt => ?_⟩
  · have s := (h.finite p p.2).1
    have : v = (c p).prime := not_not.1 fun z => by simp [fibre, (c p).zFin_of_ne z] at q
    have one : FinitePlace.mk v (N : Fld n) = 1 := by
      simpa [FinitePlace.mk_apply] using (FinitePlace.norm_eq_one_iff_notMem (Fld n) v N).2 h.level
    rw [show (c p).zp N = (c p).anomaly N by simp [(c p).anomaly_nat (NeZero.ne N), s],
      ← (c p).fieldAnomaly_rat (a := .mk0 N (by simp [NeZero.ne])) (by simp), (h.chains.fixed p).fieldAnomaly_of_sharp s,
      ← this, Units.val_mk0, one]
    simp
  · have le := h.duration_le m' s'
    have := h.deep q m s l (s'.duration_pos.trans_le le).ne' lt
    exact ⟨this, le.trans this.le⟩

variable (K : Charts S c (fun p => graph (d p)) N) {ϖ : 𝓞 (Fld n)} (O : IsGood N c (fun p => graph (d p)) ϖ (fibre S c v) (step v))
include O

end AtPrime
end FormsAsCovers.Tests.Global
