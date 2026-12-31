import GaussianModel.SteinbergRankThree.Picard.Minors.Diagonal.Germs
import GaussianModel.SteinbergRankThree.Picard.Nets.Relations.LineDifferences

noncomputable section

namespace SteinbergRankThree.Picard.Minors

open Half Lam Vertex Function Filter Relations
open Bundles (rpow_logb ell_rpow_strictMono)
open scoped NNReal

variable [Datum] {ι : Type} [Fintype ι] {R : ℕ} {ρ τ κ ρ' τ' : (ι → Hs) → ℝ≥0} {f : (ι → Hs) → ℝ}

theorem semiOn_sup : SemiOn R ρ → SemiOn R τ → SemiOn R (ρ ⊔ τ) := fun ⟨m, p, h⟩ ⟨n, q, k⟩ =>
  ⟨m * n, by positivity, ((h.pow n).sup (k.pow m)).congr fun z _ => by simp [← pow_mul, mul_comm n, (pow_left_mono (M := ℝ≥0) (m * n)).map_max]⟩

theorem semiOn_congr (h : SemiOn R ρ) (e : ∀ z ∈ region _ R, ρ z = τ z) : SemiOn R τ := h.imp fun _ => .imp_right (·.congr fun z m => by simp [e z m])

def Ratio (R : ℕ) (ρ : (ι → Hs) → ℝ≥0) : Prop := ∃ κ, SemiOn R κ ∧ (∀ z, 0 < κ z) ∧ SemiOn R (ρ * κ)

namespace Ratio

theorem of_nef (h : NefOn ⊥ (region _ R) ρ) : Ratio R ρ := ⟨1, NefOn.one.semiOn, by simp, by simpa using h.semiOn⟩

theorem congr (h : Ratio R ρ) (e : ∀ z ∈ region _ R, ρ z = τ z) : Ratio R τ :=
  h.imp fun _ h => ⟨h.1, h.2.1, semiOn_congr h.2.2 fun z m => by simp [e z m]⟩

theorem mul : Ratio R ρ → Ratio R τ → Ratio R (ρ * τ) := fun ⟨_, a, p, h⟩ ⟨_, b, q, k⟩ =>
  ⟨_, a.mul b, fun z => mul_pos (p z) (q z), by rw [mul_mul_mul_comm]; exact h.mul k⟩

theorem sup : Ratio R ρ → Ratio R τ → Ratio R (ρ ⊔ τ) := fun ⟨_, a, p, h⟩ ⟨_, b, q, k⟩ =>
  ⟨_, a.mul b, fun z => mul_pos (p z) (q z), semiOn_congr (semiOn_sup (h.mul b) (k.mul a)) fun z _ => by simp [max_mul]; congr 1 <;> ring⟩

theorem inv (h : Ratio R ρ) (p : ∀ z, 0 < ρ z) : Ratio R ρ⁻¹ :=
  let ⟨_, a, q, h⟩ := h; ⟨_, h, fun z => mul_pos (p z) (q z), semiOn_congr a fun z _ => by simp [(p z).ne']⟩

theorem rpow (h : Ratio R ρ) {c : ℚ} (n : 0 ≤ c) : Ratio R fun z => ρ z ^ (c : ℝ) := by
  lift c to ℚ≥0 using n
  have key {τ : (ι → Hs) → ℝ≥0} : SemiOn R τ → SemiOn R fun z => τ z ^ ((c : ℚ) : ℝ) := fun ⟨m, p, h⟩ =>
    ⟨c.den * m, by positivity, (h.pow c.num).congr fun z _ => by
      simp only [Pi.pow_apply, ← NNReal.rpow_natCast, ← NNReal.rpow_mul]; congr 1
      rw [Rat.cast_nnratCast, NNRat.cast_def]; push_cast; field_simp⟩
  obtain ⟨_, a, p, h⟩ := h
  exact ⟨_, key a, fun z => NNReal.rpow_pos (p z), semiOn_congr (key h) fun _ _ => NNReal.mul_rpow⟩

end Ratio

theorem Trop.ratio (h : Trop f) (R) : Ratio R fun z => (ℓ : ℝ≥0) ^ f z := by
  obtain ⟨F, p, e⟩ := h R
  refine .congr (ρ := fun z => (ℓ : ℝ≥0) ^ F (pos ∘ z)) ?_ fun z m => by rw [e z m]
  have L (n : ℤ) := Ratio.of_nef (ι := ι) (Nef.ell n R)
  clear e
  induction p with
  | one => simpa using L 1
  | coord i u =>
    obtain ⟨S, h, e⟩ := exists_spread_eq u R
    have n : NefOn ⊥ (region Hs R) (spread u.pt) := ⟨S, fun θ m => (h θ m).choose_spec.isFn, e⟩
    refine ((L 0).sup ((L 1).mul ((Ratio.of_nef (n.comp (isFn_apply i) fun z m => mem_region_pi.1 m i)).inv fun _ => spread_pos ..))).congr fun z _ => ?_
    simp [hat, ell_rpow_strictMono.monotone.map_max, NNReal.rpow_sub ell_pos.ne', rpow_logb (spread_pos ..), div_eq_mul_inv]
  | smul c _ ih =>
    obtain n | n := le_total 0 c
    · exact (ih.rpow n).congr fun z _ => by rw [← NNReal.rpow_mul, mul_comm]
    · exact ((ih.inv fun _ => NNReal.rpow_pos ell_pos).rpow (neg_nonneg.2 n)).congr fun z _ => by
        rw [Pi.inv_apply, ← NNReal.rpow_neg, ← NNReal.rpow_mul, mul_comm, Rat.cast_neg, neg_mul_neg]
  | add _ _ a b => exact (a.mul b).congr fun z _ => (NNReal.rpow_add ell_pos.ne' ..).symm
  | sup _ _ a b => exact (a.sup b).congr fun z _ => ell_rpow_strictMono.monotone.map_max.symm

end SteinbergRankThree.Picard.Minors
