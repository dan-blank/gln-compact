import GaussianModel.FormsAsCovers.Boundary.GenericSheaves.Duality.Main
import GaussianModel.FormsAsCovers.Boundary.GenericSheaves.Algebra.FinitePlaces
import GaussianModel.FormsAsCovers.ShtukaGraph.BoundaryPlaces
import GaussianModel.FormsAsCovers.Boundary.GenericSheaves.ModelAlgebras
import GaussianModel.FormsAsCovers.ShtukaGraph.Horoball.Main

noncomputable section

namespace FormsAsCovers.Boundary.Long

open Grand Grand.Limit NumberField Filter FormsAsCovers.Tests FormsAsCovers.Tests.Global Metric Mirror
open _root_.FormsAsCovers.Graph (graph band graph_nonneg Pair step)
open scoped ContDiff

variable {n m : ℕ} {P : Type} {σ : ℝ} {ψ ψ' : ℝ → ℝ}

def broad (σ : ℝ) : ContDiffBump σ := ⟨3 / 10, 1 / 3, by norm_num, by norm_num⟩

def faint (σ : ℝ) : ℝ → ℝ := (min 0 (σ - 1)).exp • (broad σ : ℝ → ℝ)

def core (σ : ℝ) : ContDiffBump σ := ⟨1 / 4, 3 / 10, by norm_num, by norm_num⟩

def reach (σ : ℝ) (j : ℕ) : ContDiffBump σ := ⟨j + 1, j + 2, by positivity, by simp⟩

def outer (σ : ℝ) (j : ℕ) (s : ℝ) : ℝ := reach σ j s * (1 - core σ s)

structure IsSmooth (ψ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  compact : HasCompactSupport ψ
  nonneg : 0 ≤ ψ
  le : ψ ≤ 1

theorem isShort_broad {a : ℝ} (l : a ≤ 1) : IsShort σ (a • (broad σ : ℝ → ℝ)) := ⟨(broad σ).contDiff.const_smul a, fun _ => (mul_le_of_le_one_left (broad σ).nonneg l).trans (broad σ).le_one,
  fun _ ne => (mem_ball.1 ((broad σ).support_eq.le (right_ne_zero_of_mul ne))).le.trans (show (1 / 3 : ℝ) ≤ 2 / 5 by norm_num)⟩

theorem isShort_faint : IsShort σ (faint σ) := isShort_broad (by simp)

theorem isSmooth_broad : IsSmooth (broad σ) := ⟨(broad σ).contDiff, (broad σ).hasCompactSupport, (broad σ).nonneg', fun _ => (broad σ).le_one⟩

theorem isSmooth_faint : IsSmooth (faint σ) := ⟨isShort_faint.1, isShort_faint.compact, smul_nonneg (Real.exp_pos _).le isSmooth_broad.nonneg, isShort_faint.le⟩

theorem isSmooth_outer (j) : IsSmooth (outer σ j) := ⟨(reach σ j).contDiff.mul (contDiff_const.sub (core σ).contDiff), (reach σ j).hasCompactSupport.mul_right,
  fun _ => mul_nonneg (reach σ j).nonneg (sub_nonneg.2 (core σ).le_one), fun _ => (mul_le_of_le_one_right (reach σ j).nonneg (sub_le_self _ (core σ).nonneg)).trans (reach σ j).le_one⟩

theorem outer_le (j) : outer σ j ≤ outer σ (j + 1) := fun s => by
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 (core σ).le_one)
  obtain l | l := le_total (dist s σ) (j + 2)
  · exact (reach σ j).le_one.trans ((reach σ _).one_of_mem_closedBall (l.trans (by simp [reach]; linarith))).ge
  exact ((reach σ j).zero_of_le_dist l).trans_le (reach σ _).nonneg

section

variable [NeZero m] [HasField m] [Graph.RankOne m] [Graph.IsGauss (Fld m)] [IsPrincipalIdealRing (𝓞 (Fld m))]

namespace IsSmooth

variable (h : IsSmooth ψ) {d : Chain m}
include h

theorem band_nonneg : 0 ≤ band d ψ := tsum_nonneg fun _ => mul_nonneg (graph_nonneg ..) (h.nonneg _)

theorem band_mono₂ (k : IsSmooth ψ') (f : d.IsFixed) (l : ψ ≤ ψ') : band d ψ ≤ band d ψ' :=
  (summable_graph_mul f h.smooth.continuous h.compact).tsum_le_tsum (fun s => mul_le_mul_of_nonneg_left (l s) (graph_nonneg ..)) (summable_graph_mul f k.smooth.continuous k.compact)

theorem flat [Divisors P] {Ω : Set P} {d : P → Chain m} (V : Graph.IsChains d) (fin : ∀ p ∈ Ω, Graph.IsFinite (d p)) :
    (fun p : Ω => band (d p) ψ) ∈ (space Ω).Convex ∧ (-fun p : Ω => band (d p) ψ) ∈ (space Ω).Convex :=
  have ⟨_, _, a, b, e⟩ := V.flatOn_finite_band h.smooth h.compact
  ⟨⟨_, a, funext fun p => (e p (fin p p.2)).1⟩, _, b, funext fun p => neg_eq_iff_eq_neg.2 (e p (fin p p.2)).2⟩

end IsSmooth

variable (σ) (c : P → Chain n) {d : P → Chain m} (f : ∀ p, (d p).IsFixed)

def ground : Ground P where
  τ p := band (d p) (faint σ)
  z j := 2 ^ j • (Boundary.Flat.fibres c j + fun p => band (d p) (outer σ j))
  band_nonneg _ := isSmooth_faint.band_nonneg
  nonneg j := nsmul_nonneg (add_nonneg (fun _ => legs_nonneg ..) fun _ => (isSmooth_outer j).band_nonneg) _
  grows j := by
    rw [← add_smul, ← mul_two, ← pow_succ]
    exact nsmul_le_nsmul_right (add_le_add (Boundary.Flat.fibres_mono j.le_succ) fun p => (isSmooth_outer j).band_mono₂ (isSmooth_outer _) (f p) (outer_le j)) _

end

variable [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [Graph.IsGauss (Fld n)]

end FormsAsCovers.Boundary.Long
