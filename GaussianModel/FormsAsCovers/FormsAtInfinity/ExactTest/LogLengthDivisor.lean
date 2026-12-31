import GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.Main

noncomputable section

namespace FormsAsCovers.Infinity.Exact
open Grand.Limit hiding Tame
open Polar Filter Topology Real
open FormsAsCovers.Infinity.Norm (Fibre Fn)
open scoped Matrix ContDiff

variable {P : Type} [Divisors P] {Y : Tests.Space P} {n N : ℕ} (L : Labels n P) {x : Point n}

open Classical in
def period (p : P) : ℝ := if h : ∃ x κ, L.At κ p x then L.z p * log (len h.choose.2.1 ^ 2) else 0

variable {L} in
theorem period_eq {κ p} (a : L.At κ p x) : period L p = L.z p * log (len x.2.1 ^ 2) := by
  have h : ∃ x κ, L.At κ p x := ⟨x, κ, a⟩
  obtain ⟨ν, b⟩ := h.choose_spec
  obtain ⟨C, lt⟩ := L.key_lt
  have key (κ) : L.key 1 κ = 0 := by simpa using lt 1 one_ne_zero κ
  obtain ⟨γ, -, c, d, one, -, e⟩ := L.unique a b one_ne_zero (by rw [key, key])
  rw [period, dif_pos h, e]
  simp [rescale, move, Polar.len_mul, one]

theorem exists_le (F : Frame n) : ∃ R ≥ 2, F.EntriesBoundedBy₄ R := by
  have h (A : Matrix (Fin n) (Fin n) ℂ) : ∀ᶠ R in atTop, ∀ i j, ‖A i j‖ ≤ R :=
    eventually_all.2 fun _ => eventually_all.2 fun _ => eventually_ge_atTop _
  refine Eventually.exists (f := atTop) ?_
  filter_upwards [eventually_ge_atTop 2, h F.h, h F.h', h (complex F.γ), h (complex F.γ'), eventually_ge_atTop (F.d : ℝ)] with R r a b c d e
  exact ⟨r, a, b, c, d, e⟩

theorem coords_rescale {c d : ℂ} (e : ‖c * d‖ = 1) (x : Point n) : coords (rescale c d x) = coords x := by
  have ne : c ≠ 0 := fun z => by simp [z] at e
  have one : (‖c‖ : ℂ) ^ 2 * (d * (starRingEnd ℂ) d) = 1 := by rw [Complex.mul_conj']; norm_cast; rw [← mul_pow, ← norm_mul, e, one_pow]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> ext i k <;> simp only [coords, rescale, Polar.len_mul, Pi.smul_apply, smul_eq_mul, Complex.star_def, map_mul] <;> push_cast
  · rw [mul_pow, ← Complex.mul_conj', mul_mul_mul_comm, mul_div_mul_left _ _ (by simpa)]
  · linear_combination x.2.2 i * (starRingEnd ℂ) (x.2.2 k) * (len x.2.1 : ℂ) ^ 2 * one

def chartLog (i : Fin n) (x : Point n) : ℝ := log (len x.2.1 ^ 2) - 2 * log ‖x.2.1 i‖

def entry (i : Fin n) : Point n →L[ℝ] ℂ := .proj i ∘L .fst ℝ (Fin n → ℂ) (Fin n → ℂ) ∘L .snd ..

variable {L} in
theorem over_period {F : Fibre Y} (hY : ∀ u, u ∈ Y.Convex ↔ IsConvex u) (ez : F.z = L.z) (lifts : L.Lifts F x) (flat : L.Flat F.H x) {i}
    (ne : x.2.1 i ≠ 0) (hα : x.2.2 ≠ 0) (det : detAt x ≠ 0) {k : Fn n} (e : k.1 =ᶠ[𝓝 x] chartLog i) (s : ℝ) {ε κ} (pos : 0 < ε) :
    F.Over (L.Lies N κ) x ε fun p y => s * (period L p - F.z p * k.1 y) := by
  have eq : (fun y => s * (log (len y.2.1 ^ 2) - k.1 y)) =ᶠ[𝓝 x] fun y => 2 * s * log ‖entry i y‖ := e.mono fun y e => by
    simp [e, chartLog, entry]; ring
  have sm : ContDiffAt ℝ 2 (fun y => log ‖entry i y‖) x := ((entry i).contDiff.contDiffAt.norm ℝ ne).log (norm_ne_zero_iff.2 ne)
  have f := Unit.flat_log (x := x) (entry i) ne (fun _ => rfl) (fun _ => rfl) fun c d => ⟨c, .inl rfl, fun _ => rfl⟩
  obtain ⟨M, z, O, o, h⟩ := flat (2 * s) _ (fun c d e y ne => by
      simp only [k.2.2 c d e y]
      simp only [rescale, Polar.len_mul, log_pow]
      rw [log_mul (fun z => by simp [z] at e) (len_pos' ne).ne']; push_cast; ring) ((contDiffAt_const.mul sm).congr_of_eventuallyEq eq) (by
    rw [Unit.jet_congr eq, Unit.jet_const_mul]
    · exact (Unit.flatJets x).smul_mem _ f
    all_goals exact sm) ε pos
  refine Labels.Loc.cover hY lifts (fun z => ne (by simp [z])) hα det (fun p c d e y => by simp only [k.2.2 c d e y]) ⟨M, z, O, o, fun κ => ?_⟩
  obtain ⟨v, c, e⟩ := h κ
  exact ⟨v, c, fun p y on m => by simp only [e p y on m, period_eq on.choose_spec.1, ez]; ring⟩

end FormsAsCovers.Infinity.Exact
