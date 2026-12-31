import GaussianModel.SteinbergRankThree.Frames.TightSystems.RationalJetSystems
import GaussianModel.SteinbergRankThree.Frames.TightSystems.JetBundle.Basic
import GaussianModel.SteinbergRankThree.Frames.TightSystems.JetBundle.StackInclusions
import GaussianModel.SteinbergRankThree.Frames.TightSystems.Entropy.JetInclusions
import GaussianModel.SteinbergRankThree.Frames.TightSystems.Balls.Defs
import GaussianModel.SteinbergRankThree.Frames.Degrees.QuotientJets
import GaussianModel.SteinbergRankThree.Frames.Degrees.MixtureBounds.MixtureDegree

noncomputable section

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Real

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {Φ : Type} [Group Φ] [TopologicalSpace Φ] {E α : Profile G} {X Y : Sys Ω} {ε δ w d : ℝ} {t : Finset Φ}

omit [Complete Ω] [IsRich Ω] in
theorem _root_.SteinbergRankThree.Frames.IsCell.scale {S : Frames Ω G P} (e : S.IsCell E) (p : 0 < w) : S.IsCell (w • E) :=
  ⟨(Divisor.tsupport_smul_subset ..).trans e.small, Divisor.peak_pos.1 (by simpa [p.le] using mul_pos p (Divisor.peak_pos.2 e.ne_zero))⟩

namespace Symmetries
variable (R : v.Symmetries Φ)

def HasScaled (t : Finset Φ) (ε w : ℝ) (α : Profile G) (X : Sys Ω) : Prop := ∀ φ ∈ t, ∀ s,
  v.Has ε (exp s * ((R.scaling φ).scale * w)) (exp s • (R.scaling φ).app α) (R.conj (R.Fr s * φ) X)

variable {R} in
theorem HasScaled.trans (h : R.HasScaled t ε w α X) (i : ∀ φ, Into v.const δ (R.conj φ X) (R.conj φ Y)) (y : Y.Over R.const R.field) :
    R.HasScaled t (ε + δ) w α Y := fun φ m s => (h φ m s).trans (i _) (R.over_conj _ y)

variable [v.Pointed]

def DegScaled (t : Finset Φ) (X : Sys Ω) (d : ℝ) : Prop :=
  ∀ φ ∈ t, ∀ s, v.DegLe (R.conj (R.Fr s * φ) X) (exp s * ((R.scaling φ).scale * d))

variable {R}

theorem DegScaled.mono (h : R.DegScaled t X d) (l : d ≤ w) : R.DegScaled t X w :=
  fun φ m s => (h φ m s).mono (by have := R.scale_pos φ; gcongr)

theorem DegScaled.mul (h : R.DegScaled t X d) (k : R.DegScaled t Y w) (x : X.Over R.const R.field) (y : Y.Over R.const R.field) :
    R.DegScaled t (X * Y) (d + w) := fun φ m s => by rw [R.conj_mul _ x y]; convert (h φ m s).mul (k φ m s) using 1; ring

theorem DegScaled.pow (h : R.DegScaled t X d) (x : X.Over R.const R.field) (n : ℕ) : R.DegScaled t (X ^ n) (n * d) :=
  fun φ m s => by rw [R.conj_pow _ x]; convert (h φ m s).pow n using 1; ring

theorem HasFractions.exists_single (h : R.HasFractions) (t φ) (e : S.IsCell ((R.scaling φ).app α)) (f : S.bound * α.peak ≤ w) (p : 0 < ε) :
    ∃ X d, Sys.Over X R.const R.field ∧ R.HasScaled {φ} ε w α X ∧ R.DegScaled t X d := by
  obtain ⟨B, b, H⟩ := h (w := (R.scaling φ).scale * w) e.ne_zero e.small
    (by rw [Scaling.peak_app, mul_left_comm]; exact mul_le_mul_of_nonneg_left f (R.scale_pos φ).le) ε p
  have r χ : exc ⊤ (R.act χ B) = exc ⊤ B := by simpa using (R.act χ).toPartialRankEmbedding.exc_apply_apply R.field.top b.mem
  have q : 0 < exc ⊤ B := r _ ▸ (Sys.over_sys.1 (H 0).over).2.2
  have o : (sys ⊤ B).Over R.const R.field := Sys.over_sys.2 ⟨R.const.top, b.mem, q⟩
  have c s χ : R.conj (R.Fr s * χ) (R.conj φ⁻¹ (sys ⊤ B)) = sys ⊤ (R.act (φ⁻¹ * χ * R.Fr s) B) := by
    rw [← R.mul_conj _ _ o, R.conj_sys _ R.const.top b.mem, R.Fr_comm, mul_assoc]; simp
  obtain ⟨K, -, k⟩ := v.exists_degLe_of_deficit
  obtain ⟨d, D⟩ := ((eventually_all_finset t).2 fun χ _ => show ∀ᶠ d in atTop, ∀ s,
      v.DegLe (R.conj (R.Fr s * χ) (R.conj φ⁻¹ (sys ⊤ B))) (exp s * ((R.scaling χ).scale * d)) by
    obtain ⟨C, l⟩ := b.deficit (φ⁻¹ * χ)
    filter_upwards [(tendsto_id.const_mul_atTop (R.scale_pos χ)).eventually_ge_atTop (K * C / exc ⊤ B)] with d le s
    rw [c]
    refine (k (R.field_le (R.act.mem _ b.mem)) (fun e => by simp [← r (φ⁻¹ * χ * R.Fr s), e] at q) fun T m o => l s T m ?_).mono ?_
    · simpa only [R.act.inv_apply_apply _ b.mem] using (R.act (φ⁻¹ * χ * R.Fr s)⁻¹).on (R.act.mem _ b.mem) o
    · rw [r]; exact le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left le (exp_pos s).le)).exists
  exact ⟨_, d, R.conj_over φ⁻¹ o, by simpa [HasScaled, c] using H, D⟩

theorem HasFractions.exists_scaled (h : R.HasFractions) (e : ∀ φ ∈ t, S.IsCell ((R.scaling φ).app α)) (f : S.bound * α.peak ≤ w) (p : 0 < ε) :
    ∃ X, ∃ d > 0, Sys.Over X R.const R.field ∧ R.HasScaled t ε w α X ∧ R.DegScaled t X d := by
  classical
  suffices ∀ t', ∃ X d, Sys.Over X R.const R.field ∧ R.HasScaled t ε w α X ∧ R.DegScaled t' X d from
    let ⟨X, d, o, a, b⟩ := this t; ⟨X, max d 1, by positivity, o, a, b.mono (le_max_left ..)⟩
  intro t'
  induction t using Finset.induction with
  | empty => exact ⟨1, 0, by simp, by simp [HasScaled], fun _ _ _ => by simpa using Var.DegLe.one⟩
  | insert φ t _ ih =>
    rw [Finset.forall_mem_insert] at e
    obtain ⟨X, d, x, a, b⟩ := h.exists_single t' φ e.1 f p
    obtain ⟨Y, d', y, a', b'⟩ := ih e.2
    refine ⟨_, _, x.mul y, ?_, b.mul b' x y⟩
    simp only [HasScaled, Finset.forall_mem_insert, R.conj_mul _ x y]
    exact ⟨fun s => (a φ (by simp) s).mul_right (R.over_conj _ y), fun χ m s => (a' χ m s).mul_left (R.over_conj _ x)⟩

variable [v.Twists]

end Symmetries
end SteinbergRankThree.Surface.Var
