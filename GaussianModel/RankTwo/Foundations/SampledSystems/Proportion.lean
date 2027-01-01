import GaussianModel.RankTwo.Foundations.SampledSystems.Defs
import GaussianModel.MaassForms.Variety.Hull.SourceKernel

namespace RankTwoForms.Weight
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Hulls Finset

variable {K K' : Lin} [Ranked K] [Ranked K'] {P Q ι : Type} [Finite ι] (w : Weight P) {N J J' X : K.Sub ι} {A A' : P → K.Sub ι}

@[simp] theorem share_nonneg (A : P → K.Sub ι) (J) : 0 ≤ w.share A J := w.nonneg fun _ => exc_nonneg ..

@[gcongr] theorem share_mono (a : ∀ z, A' z ≤ A z) (l : J ≤ J') : w.share A J ≤ w.share A' J' := w.mono fun z => excess_mono₃ l (a z)

theorem share_le_share (A : P → K.Sub ι) (l : J ≤ J') : w.share A J ≤ w.share A J' := w.share_mono (fun _ => le_rfl) l

theorem share_eq_zero (h : ∀ z, J ≤ A z) : w.share A J = 0 := by simp [share, excess_eq_zero₂.2 (h _)]

@[simp] theorem share_bot (A : P → K.Sub ι) : w.share A ⊥ = 0 := w.share_eq_zero fun _ => bot_le

@[simp] theorem share_quot_self (A : P → K.Sub ι) (J) : w.share (fun z => A z ⊔ J) J = 0 := w.share_eq_zero fun _ => le_sup_right

@[simp] theorem share_const (X J : K.Sub ι) : w.share (fun _ => X) J = w.mass * exc J X := w.const _

@[simp] theorem share_map (e : P → Q) (A : Q → K.Sub ι) (J) : (w.map e).share A J = w.share (fun z => A (e z)) J := rfl

theorem share_le_add_mass_mul_excess (A : P → K.Sub ι) (J J') : w.share A J ≤ w.share A J' + w.mass * exc J J' := by
  simpa [share, add_comm] using w.mono fun z => excess_triangle₄ J J' (A z)

theorem share_le_add_kernel (A A' : P → K.Sub ι) (J) : w.share A J ≤ w.share A' J + w fun z => exc (A' z) (A z) := by
  simpa [share] using w.mono fun z => excess_triangle₄ J (A' z) (A z)

theorem abs_share_sub_le (A : P → K.Sub ι) (J J') : |w.share A J - w.share A J'| ≤ w.mass * dist J J' := by
  rw [abs_sub_le_iff, dist_eq_excess_add_excess]
  constructor <;> nlinarith [w.share_le_add_mass_mul_excess A J J', w.share_le_add_mass_mul_excess A J' J, exc_nonneg J J', exc_nonneg J' J, w.mass_nonneg]

@[fun_prop] theorem continuous_share (A : P → K.Sub ι) : Continuous (w.share A) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨_, w.mass_nonneg⟩) (w.abs_share_sub_le A)).continuous

@[fun_prop] theorem _root_.RankTwoForms.Bdd.share {T : Type*} (A : T → P → K.Sub ι) (J : T → K.Sub ι) : Bdd fun t => w.share (A t) (J t) :=
  .of_mem fun _ => ⟨w.share_nonneg .., w.share_mono (fun _ => bot_le) le_top⟩

theorem share_inf_kernel (l : J ≤ N) (A : P → K.Sub ι) : w.share (fun z => N ⊓ A z) J = w.share A J := by simp [share, excess_inf_right_of_le₂ l]

@[simp] theorem share_inf_self (A : P → K.Sub ι) (N) : w.share (fun z => N ⊓ A z) N = w.share A N := w.share_inf_kernel le_rfl A

@[simp] theorem share_emb (σ : Emb K K') (A : P → K.Sub ι) (J) : w.share (fun z => σ (A z)) (σ J) = w.share A J := by simp [share]

theorem share_spec_le (x : Spec K K') (A : P → K.Sub ι) (J) : w.share (fun z => x (A z)) (x J) ≤ w.share A J := w.mono fun _ => x.excess_spec_le ..

end RankTwoForms.Weight
