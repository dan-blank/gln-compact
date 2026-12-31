import GaussianModel.Foundations.Integers.Main
import GaussianModel.Foundations.CurveSquare.Main
import GaussianModel.Foundations.CodesAndCurves.Rigidity.AnyConstant

noncomputable section
namespace QuaternionForms.Text.Completions.Constants
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Galois GaussianFoundations.Rules GaussianFoundations.Probe Lin.Sub Filter Topology
variable {Λ Λ' : Lin} [World Λ] [World Λ'] {Z : Flow} {ι : Type} [Finite ι] {A X Y' Y : Λ.Sub ι}

section Keeps
variable {φ : Ext Λ Λ'} (k : φ.Keeps)
include k

theorem hp_map (b : ℝ) (A : Λ.Sub ι) (w : ℝ) : hp b (φ A) w = hp b A w := by
  refine le_antisymm (hp_le fun X x => ?_) (hp_le fun X x => ?_)
  · have := k (D := 0) (w := w) (m := hp b A w) (R' := ⊥) (R := A) (abs_nonneg b) (fun X x => by
      have := le_hp x b A w
      simp [x, excess_eq_zero₂.2 (bot_le (a := X))]; linarith) X x
    simp [← Pi.zero_def, x, excess_eq_zero₂.2 (bot_le (a := X))] at this; linarith
  · simpa [φ.ht_eq x] using le_hp (φ.bdl_iff.2 x) b (φ A) w

theorem smoothing_map (b : ℝ) (A : Λ.Sub ι) (w : ℝ) : smoothing b (φ A) w = φ (smoothing b A w) := by
  have s := subbundle_smoothing b A
  refine (eq_of_le_of_rk_le (le_smoothing (φ.bdl_iff.2 (s w)) (by simp [hp_map k, φ.ht_eq (s w), hp_eq b A])) ?_).symm
  rw [Emb.rk_eq]
  refine ge_of_tendsto ((continuous_rk.tendsto _).comp ((tendsto_smoothing_right b A w).mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self))) ?_
  filter_upwards [self_mem_nhdsWithin] with v (l : w < v)
  have h := le_hp (subbundle_smoothing b (φ A) w) b (φ A) v
  have e := hp_eq b (φ A) w
  rw [hp_map k] at h e
  exact le_of_mul_le_mul_left (by simp only [Function.comp]; linarith [le_hp (s v) b A w, hp_eq b A v]) (sub_pos.2 l)

end Keeps

variable (Λ Z) in
structure Flowing where
  old : SubField Λ
  new : SubField Λ
  le : old ≤ new
  act : Acts Z new
  act_mem {ι : Type} [Finite ι] (u) {X : Λ.Sub ι} : old X → old (act u X)
  steps : old.toClass.HasSteps
  smoothing {A : Λ.Sub Unit} : old A → ∀ b w, old (smoothing b A w)
  ht_act {ι : Type} [Finite ι] (u) {X : Λ.Sub ι} : old X → Bdl X → Bdl (act u X) ∧ ht (act u X) = Z.exp u * ht X

variable [HasCopies Λ] {Θ : Theta Λ} (N : Cover Θ Z)

theorem cover_ht (u : Z) (x : N.field X) (b : Bdl X) : Bdl (N.act u X) ∧ ht (N.act u X) = Z.exp u * ht X := by
  obtain ⟨_, _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  obtain ⟨c, e⟩ := R.curve.bundle_translate_and_height (R.alg x) (R.ext.bdl_iff.2 b) u
  rw [R.tr_ext x] at c e
  rw [R.ext.bdl_iff] at c
  exact ⟨c, by rwa [R.ext.ht_eq c, R.ext.ht_eq b] at e⟩

end QuaternionForms.Text.Completions.Constants
