import GaussianModel.FormsAsCovers.SheafTests.GlobalAtlas.PatchExistence
import GaussianModel.FormsAsCovers.ShtukaGraph.Bands.Main
import GaussianModel.FormsAsCovers.ShtukaGraph.Bands.ThetaProfileEquations

noncomputable section
namespace FormsAsCovers.Tests.Global
open Grand Grand.𝔸 Grand.Limit FormsAsCovers.Tube NumberField Filter
open FormsAsCovers.Graph (graph band IsChains)
open scoped ContDiff
variable {n m N : ℕ} {P : Type} [Divisors P] {S : Set P} {c : P → Chain n} {d : P → Chain m} {ψ : ℝ → ℝ} {I : Set ℝ}
  [HasField m] [Graph.RankOne m] [Graph.IsGauss (Fld m)] [IsPrincipalIdealRing (𝓞 (Fld m))]

theorem graph_apart {c : Chain m} {σ σ'} (f : c.IsFixed) (a : graph c σ ≠ 0) (b : graph c σ' ≠ 0) (l : |σ - σ'| < Real.log 2) : σ = σ' := by
  obtain ⟨v, x, y⟩ | ⟨-, z⟩ := Graph.graph_cases f b
  swap; exact by_contra fun ne => a (z σ ne)
  obtain ⟨s, h⟩ := (Graph.isProgression f x y).support
  obtain ⟨⟨i, rfl⟩, j, rfl⟩ := And.intro ((h σ).1 a) ((h σ').1 b)
  obtain rfl | ne := eq_or_ne i j
  · rfl
  have two : Real.log 2 ≤ Graph.step v := Real.log_le_log two_pos (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)
  have one : (1 : ℝ) ≤ |(i : ℝ) - j| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.2 ne)
  rw [add_sub_add_left_eq_sub, ← sub_mul, abs_mul] at l
  nlinarith [le_abs_self (Graph.step v), abs_nonneg (Graph.step v)]

variable (S c d N ψ) in
def strict : S → ℝ := fun p => max (band (d p) ψ - (c p).zp N) 0

theorem band_eq_zero_of_not_isFinite₂ {c : Chain m} (f : c.IsFixed) (no : ¬Graph.IsFinite c) : band c ψ = 0 := by
  simp [band, fun σ => not_imp_comm.1 (Graph.isFinite_of_graph (σ := σ) f) no]

theorem band_mem_div (V : IsChains d) (fin : ∀ p ∈ S, (d p).z = 0 ∨ (d p).mirror.z = 0) (s : ContDiff ℝ ∞ ψ) (k : HasCompactSupport ψ) :
    (fun p : S => band (d p) ψ) ∈ (space S).Div ∧ ∃ v ∈ (space S).Convex, ∀ p : S, max (band (d p) ψ) 0 = max (-v p) 0 := by
  have one {ψ} (s : ContDiff ℝ ∞ ψ) (k : HasCompactSupport ψ) : ∃ v ∈ (space S).Convex, ∀ p : S, max (band (d p) ψ) 0 = max (-v p) 0 := by
    obtain ⟨⟨_, v, -, cv, ev⟩, u, m, le, pos⟩ := And.intro (V.flatOn_finite_band s k) (V.exists_cover s.continuous k)
    refine ⟨fun p => max (v p) (-u p), ⟨_, Divisors.sup_mem cv (Divisors.unit_mem (neg_mem m)), rfl⟩, fun p => ?_⟩
    by_cases f : Graph.IsFinite (d p)
    · have a : band (d p) ψ = -v p := (ev p f).2
      have b := le p f
      clear * - a b; grind
    · simp [band_eq_zero_of_not_isFinite₂ (V.fixed p) f, not_lt.1 (mt (pos p (fin p p.2)) f)]
  obtain ⟨⟨v, a, x⟩, w, b, y⟩ := And.intro (one s k) (one s.neg k.neg)
  refine ⟨?_, v, a, x⟩
  have := Space.mem_div a; have := Space.mem_div b
  convert (by divisor : -v ⊔ 0 - -w ⊔ 0 ∈ (space S).Div) using 1
  ext p; simp [← x, ← y, band, tsum_neg]

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N]

variable (K : Charts S c (fun p => graph (d p)) N) (V : IsChains d) (fin : ∀ p ∈ S, (d p).z = 0 ∨ (d p).mirror.z = 0)
  (trop : ∀ p ∈ S, Tropical (c p) (graph (d p)))
include V trop

theorem Charts.band_eq_graph_mul₂ {i p} (q : 0 < (K.patch i).e p) (short : ∀ σ, ψ σ ≠ 0 → |σ - spot (K.point i p)| < Real.log 2) :
    0 < graph (d p) (spot (K.point i p)) ∧ 0 ≤ (K.patch i).main p ∧ band (d p) ψ = graph (d p) (spot (K.point i p)) * ψ (spot (K.point i p)) := by
  have st := (K.isChart i).stays q
  have := trop p p.2 (Frame.toGL (move i.1 ((K.patch i).label p))) ((frames n).mul_mem i.2 ((K.isChart i).linear q))
  rw [view_toGL, position_toGL] at this
  obtain ⟨j, l⟩ := (this st).le
  have le := ((le_add_of_nonneg_right (st.age_nonneg _)).trans (le_add_of_nonneg_right (st.mirror.age_nonneg _))).trans l
  have pos : 0 < graph (d p) (spot (K.point i p)) := st.duration_pos.trans_le le
  exact ⟨pos, ((K.isChart i).main q).ge.trans' (sub_nonneg.2 le), tsum_eq_single _ fun σ ne => by_contra fun z =>
    ne (graph_apart (V.fixed p) (left_ne_zero_of_mul z) pos.ne' (short σ (right_ne_zero_of_mul z)))⟩

include fin

end FormsAsCovers.Tests.Global
