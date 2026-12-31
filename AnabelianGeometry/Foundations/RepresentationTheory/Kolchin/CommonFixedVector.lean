import AnabelianGeometry.Foundations.RepresentationTheory.Kolchin.NilpotentMatrices

namespace PadicSections
namespace G
namespace KolchinRankTwoFixed

open Matrix

variable {E : Type} [Field E]

theorem tr_sub (g : Matrix (Fin 2) (Fin 2) E) (h : Matrix.trace g = 2) :
    Matrix.trace (g - 1) = 0 := by
  simp [Matrix.trace_sub, h]

theorem det_sub (g : Matrix (Fin 2) (Fin 2) E) (hd : g.det = 1) (h : Matrix.trace g = 2) :
    (g - 1).det = 0 := by
  rw [Matrix.det_fin_two] at hd ⊢
  rw [Matrix.trace_fin_two] at h
  simp
  linear_combination hd - h

theorem nil (g : Matrix (Fin 2) (Fin 2) E) (hd : g.det = 1) (h : Matrix.trace g = 2) :
    (g - 1) * (g - 1) = 0 := by
  rw [KolchinRankTwoLinear.sq_eq, tr_sub g h, det_sub g hd h]; simp

theorem fix (h g : Matrix (Fin 2) (Fin 2) E) (hh : h.det = 1) (th : Matrix.trace h = 2)
    (hg : g.det = 1) (tg : Matrix.trace g = 2) (tgh : Matrix.trace (g * h) = 2)
    (hne : h - 1 ≠ 0) (v : Fin 2 → E) (hv : v ≠ 0) (hNv : (h - 1) *ᵥ v = 0) :
    g *ᵥ v = v := by
  have hMN : (g - 1) * (h - 1) = g * h - g - h + 1 := by
    simp only [sub_mul, mul_sub, Matrix.mul_one, Matrix.one_mul]; abel
  have tMN : Matrix.trace ((g - 1) * (h - 1)) = 0 := by
    rw [hMN]; simp [Matrix.trace_sub, Matrix.trace_add, tgh, tg, th]
  have anti : (g - 1) * (h - 1) + (h - 1) * (g - 1) = 0 := by
    rw [KolchinRankTwoLinear.anticomm _ _ (tr_sub g tg) (tr_sub h th), tMN, zero_smul]
  have hNM : (h - 1) * (g - 1) = -((g - 1) * (h - 1)) := eq_neg_of_add_eq_zero_right anti
  set w := (g - 1) *ᵥ v with hw
  have hNw : (h - 1) *ᵥ w = 0 := by
    rw [hw, Matrix.mulVec_mulVec, hNM, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hNv,
      Matrix.mulVec_zero, neg_zero]
  have hMw : (g - 1) *ᵥ w = 0 := by
    rw [hw, Matrix.mulVec_mulVec, nil g hg tg, Matrix.zero_mulVec]
  obtain ⟨c, hc⟩ := KolchinRankTwoLinear.line (h - 1) v w hne hv hNv hNw
  have hw0 : w = 0 := by
    have e : (c * c) • v = 0 := by
      have := hMw
      rw [hc, Matrix.mulVec_smul, ← hw, hc, smul_smul] at this
      exact this
    rcases smul_eq_zero.mp e with h0 | h0
    · have : c = 0 := mul_self_eq_zero.mp h0
      rw [hc, this, zero_smul]
    · exact absurd h0 hv
  have : g = (g - 1) + 1 := by abel
  rw [this, Matrix.add_mulVec, ← hw, hw0, Matrix.one_mulVec, zero_add]

end KolchinRankTwoFixed
end G
end PadicSections
