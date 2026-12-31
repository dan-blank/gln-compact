module

public import AbcConjecture.Foundations.WittJets.LiouvillePoints.Defs
import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationGeometry.StepIdentities
import AbcConjecture.Foundations.HarderNarasimhan.TensorTripod.HalfLevels

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AbcFoundations.Heights.FiltrationInterval
open HCone Fil
variable {L : Type*} [RkLat L] {a : ℝ} {k : ℝ≥0} {y u v : Fil L}

def midLev (a : ℝ) (k : ℝ≥0) (t : ℝ) : ℝ := min (max (t - a) 0) k

def restLev (a : ℝ) (k : ℝ≥0) (t : ℝ) : ℝ := max (min t a) (t + -k)

theorem midLev_mem (t : ℝ) : 0 ≤ midLev a k t ∧ midLev a k t ≤ k :=
  ⟨le_min (le_max_right _ _) k.coe_nonneg, min_le_right _ _⟩

theorem restLev_add_midLev : restLev a k + midLev a k = id := by
  funext t
  have := k.coe_nonneg
  simp only [Pi.add_apply, restLev, midLev, id, min_def, max_def]
  split_ifs <;> linarith

theorem lev_rest (a : ℝ) (k : ℝ≥0) : Lev (restLev a k) := by
  refine ⟨fun s t h => by unfold restLev; gcongr, 1 + k, fun t => ?_⟩
  have sum : restLev a k t + midLev a k t = t := congrFun restLev_add_midLev t
  obtain ⟨h₀, h₁⟩ := midLev_mem (a := a) (k := k) t
  have := mul_nonneg k.coe_nonneg (abs_nonneg t)
  rw [abs_le]
  constructor <;> nlinarith [le_abs_self t, neg_abs_le t]

theorem lipschitz_restLev (a : ℝ) (k : ℝ≥0) : LipschitzWith 1 (restLev a k) := by
  have lip := (LipschitzWith.id.min_const a).max (isometry_add_right (-(k : ℝ))).lipschitzWith
  rwa [max_self] at lip

def rest (a : ℝ) (k : ℝ≥0) (y : Fil L) : Fil L := comp (restLev a k) (lev_rest a k) y

theorem rest_step (c : ℝ) : (rest a k y).step c = if c ≤ a then y.step c else y.step (c + k) := by
  have := k.coe_nonneg
  split_ifs with h
  · refine FilGeometry.comp_step_of_iff _ _ fun b => ?_
    simp only [restLev, le_min_iff, le_max_iff, h, and_true, or_iff_left_iff_imp]
    exact fun _ => by linarith
  · refine FilGeometry.comp_step_of_iff _ _ fun b => ?_
    simp only [restLev, le_min_iff, le_max_iff, h, and_false, false_or, le_add_neg_iff_add_le]

theorem within_rest {r : ℝ} (h : y.Within r) : (rest a k y).Within (r + k) where
  low c hc := by
    rw [rest_step]
    split_ifs <;> exact h.low _ (by linarith [k.coe_nonneg])
  high c hc := by
    rw [rest_step]
    split_ifs <;> exact h.high _ (by linarith [k.coe_nonneg])

theorem dist_rest_le (u v : Fil L) : dist (rest a k u) (rest a k v) ≤ dist u v := by
  simpa only [rest, NNReal.coe_one, one_mul] using
    (comp_lip (lev_rest a k) (lipschitz_restLev a k)).dist_le_mul u v

def OnChain (y u : Fil L) : Prop := ∀ c, u.step c = ⊤ ∨ u.step c = ⊥ ∨ ∃ b, y.step b = u.step c

theorem onChain_rest : OnChain y (rest a k y) := fun c => by
  rw [rest_step]
  split_ifs <;> simp

end AbcFoundations.Heights.FiltrationInterval
