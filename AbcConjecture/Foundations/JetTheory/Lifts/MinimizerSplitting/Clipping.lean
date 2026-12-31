module

public import AbcConjecture.Foundations.JetTheory.Lifts.MinimizerSplitting.LowerError
public import AbcConjecture.Foundations.JetTheory.Lifts.MinimizerSplitting.SizesAtPrime
public import AbcConjecture.Foundations.JetTheory.Lifts.Averaging
import AbcConjecture.Foundations.JetTheory.Lifts.LevelZeroCurves

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.MinimizerSplitting
open HCone

section Hat
variable {q q' m : ℕ} [NeZero q] [NeZero q'] [NeZero m]

omit [NeZero q] [NeZero q'] in
theorem exists_hat_off {s : Sc} (B : Box q q') {E₀ : NameSampleSpace → ZMod m} (h₀ : Hat s E₀ (iv B.Y)) :
    ∃ E : NameSampleSpace → ZMod m, Hat s E (iv B.Y) ∧ Indep B.X (pair B.Y E) ∧ ∀ v, variableMap₂ (B.g v) E = E := by
  classical
  have locY : Loc B.Y := ⟨_, dependsOn_coord _ _⟩
  have unit : Indep E₀ fun _ => () := ⟨h₀.1.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z => by simp [pr]⟩
  obtain ⟨E, U, hd, hE, -, near, fE⟩ := hat_fresh (V := rs m (iv B.Y))
    (locY.funOf fun _ _ e => by simp only [rs, iv, e]) h₀.1 unit B.I
  have fE' : FunOf E (pair B.Y (CoordinateRestriction₂ U)) := fun _ _ e => fE _ _ <| by
    simp only [pair, rs, iv, (Prod.mk.inj e).1, (Prod.mk.inj e).2]
  refine ⟨E, ⟨hE, near.trans h₀.2⟩, ?_, fun v => variable_fixed_of_funOf fE' (funext fun ω => Prod.ext
    (congrFun (B.shiftCoordSnd v) ω) (congrFun (Renaming.varMove_eq_of_disjoint (B.ren v) hd (dependsOn_coordinateRestriction₄ U)) ω))⟩
  refine (indep_of_disjoint (Z' := pair B.Y (CoordinateRestriction₂ U)) (I' := insert (nm q' B.lY) U) (dependsOn_coord _ _)
    (fun ω ω' h => Prod.ext (dependsOn_coord _ _ fun n hn => h n ?_) (dependsOn_coordinateRestriction₄ U fun n hn => h n ?_)) ?_).mono
    funOf_refl (funOf_pair funOf_fst fE')
  · simp [show n = _ by simpa using hn]
  · simp [Finset.mem_coe.1 hn]
  · rw [Finset.disjoint_singleton_left, Finset.mem_insert, not_or]
    exact ⟨B.ne, Finset.disjoint_left.1 hd (by simp)⟩

theorem prob_le_add₂ {A B C : NameSampleSpace → Prop} (h : ∀ ω, A ω → B ω ∨ C ω) : pr A ≤ pr B + pr C :=
  (measureReal_mono (s₂ := {ω | B ω} ∪ {ω | C ω}) h).trans (measureReal_union_le _ _)

omit [NeZero m] in
theorem prob_residue_shift_ne_le {X : NameSampleSpace → ZMod q} {Y : NameSampleSpace → ZMod q'} {E : NameSampleSpace → ZMod m} (hX : Unif X) (hi : Indep X Y) (v : ℕ) :
    pr (fun ω => ((X ω).val : ZMod m) + ((v : ℤ) : ZMod m) * E ω ≠ ((sh X (fun ω => v * iv Y ω) ω).val : ZMod m)) ≤
      pr (fun ω => E ω ≠ rs m (iv Y) ω) + v * q' / q := by
  have wrap := prob_wrap_le (V := fun ω => v * iv Y ω) (m := v * q') hX
    (hi.mono funOf_refl fun _ _ e => by simp only [iv, e]) fun ω => by
      have : ((Y ω).val : ℝ) ≤ q' := by exact_mod_cast (ZMod.val_lt _).le
      simp only [iv, Int.cast_mul, Int.cast_natCast]
      rw [abs_of_nonneg (by positivity)]
      gcongr
  refine (prob_le_add₂ fun ω h => ?_).trans (add_le_add le_rfl wrap)
  by_contra! e
  have cast := congrArg (Int.cast : ℤ → ZMod m) e.2
  simp only [iv, Int.cast_add, Int.cast_mul, Int.cast_natCast] at cast
  exact h (by simp only [e.1, rs, iv, Int.cast_natCast, cast])
end Hat

theorem chain {p : ℕ} [Fact p.Prime] [NeZero p] {Wb : ResData p} {n : ℕ} {lam η : ℝ} (S : Site Wb n lam η)
    (L : CurveLat S.W.M S.W.mass) {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → AlgebraicClosure (ZMod p)} {ϑ : ℝ≥0}
    {r : ℕ} {π R : ℝ} (hϑ : 0 < ϑ) (hν : Spread ν π) (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) (hR : 0 ≤ R)
    (hr : R + ϑ ≤ r * ϑ) (g : ι → Ren) {w : S.W.M.F} (hw : InRange w R) {zb : Wb.M.F} (hz : OnMesh zb ϑ (r * ϑ))
    {ξ : Fil L.S} (hξ : L.IsMin ν ϑ (fun i => g i • w) ξ) :
    ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * (ϑ : ℝ) ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → dist (loFib Wb.mass ν ϑ r (fun i => g i • zb) σ 0) (S.inc (L.evF 0 ξ)) ≤
        √(err σ) + dist zb (S.inc w) + 9 * √r * ϑ := by
  obtain ⟨L'⟩ := exists_curveLat Wb.M Wb.mass
  have pos : (0 : ℝ) < ϑ := hϑ
  have hr₁ : (1 : ℝ) ≤ r := le_of_mul_le_mul_right (by linarith) pos
  have width : 2 * (r * ϑ) * π ≤ ϑ := by
    have : r * π ≤ r ^ 3 * π := by gcongr; exact le_self_pow₀ hr₁ (by norm_num)
    nlinarith
  have mesh : ∀ i, OnMesh (g i • zb) ϑ (r * ϑ) := fun i => (g_step_range (g i)).2 hz
  have range : ∀ i, InRange (g i • w) R := fun i => (g_step_range (δ := 0) (g i)).1 hw
  have range' : ∀ i, InRange (S.inc (g i • w)) (r * ϑ) := fun i => InRange.mono (R := R)
    ⟨(congrArg (S.φ.app Unit) (range i).1).trans (map_top _), fun a ha =>
      (congrArg (S.φ.app Unit) ((range i).2 a ha)).trans (map_bot _)⟩ (by linarith)
  obtain ⟨ξ₁, h₁, -⟩ := L'.exists_min hν pos (by positivity) width _ fun i => (mesh i).2
  obtain ⟨ξ₂, h₂, -⟩ := L'.exists_min hν pos (by positivity) width _ range'
  obtain ⟨err, e₀, e₁, e₂⟩ := lo_near Wb.mass L' hϑ hν hπ mesh h₁
  refine ⟨err, e₀, e₁, fun σ hσ => ?_⟩
  have lip : dist ξ₁ ξ₂ ≤ dist zb (S.inc w) := (h₁.lip h₂).trans <|
    Finset.expect_le Finset.univ_nonempty fun i _ => by rw [S.inc_act, _root_.dist_smul]
  have compare : dist (S.inc (L.evF 0 ξ)) (L'.evF 0 ξ₂) ≤ 9 * √r * ϑ :=
    lo_compare S.W.mass Wb.mass S.φ S.lg L L' hϑ hν hπ hR hr range hξ h₂ 0
  linarith [dist_triangle4_right (loFib Wb.mass ν ϑ r (fun i => g i • zb) σ 0) (S.inc (L.evF 0 ξ)) (L'.evF 0 ξ₁)
    (L'.evF 0 ξ₂), Real.le_sqrt_of_sq_le (e₂ σ hσ 0), L'.lipschitz_dist_evalFil_le 0 ξ₁ ξ₂]

end AbcFoundations.JetTheory.MinimizerSplitting
