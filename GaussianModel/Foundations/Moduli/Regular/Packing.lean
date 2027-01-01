import GaussianModel.Foundations.Moduli.Regular.Tame

noncomputable section
namespace GaussianFoundations.Moduli
open Lin.Sub Sheaf Filter Topology Set Rules MeasureTheory GaussianFoundations.Flow

variable {ι κ : Type} [Finite ι] [Finite κ] {S : Set Site}

section
variable {L Ω : Lin} [Tensor L] [Tensor Ω] {Φ : L.Sub (ι ⊕ Unit)} {Ψ : L.Sub (κ ⊕ Unit)} {X Y : L.Sub (ι × κ)}

structure TwoPackings (S : Set Site) (Φ : L.Sub (ι ⊕ Unit)) (Ψ : L.Sub (κ ⊕ Unit)) : Prop where
  fst : IsPacking Φ
  snd : IsPacking Ψ
  on_fst : On Sᶜ Φ
  on_snd : On Sᶜ Ψ
  indep : Indep Φ Ψ

namespace TwoPackings
variable (h : TwoPackings S Φ Ψ)
include h

theorem symm : TwoPackings S Ψ Φ := ⟨h.2, h.1, h.4, h.3, h.5.symm⟩

variable {C P : Class L} (x : PPoint C P Ω) (m : C Φ) (m' : C Ψ)
include m m'

end TwoPackings
end

namespace SmoothCurve
variable {L Ω : Lin} [World L] [Sheaves L] [Places L] [Tensor Ω] (c : SmoothCurve L) {g : Equiv.Perm Site} {k k' : ℕ} {φ ψ : line → ℝ}

theorem continuous_K_add_shift (F : Rules.Factor c.square) (p : IsProfile φ) (q : IsProfile ψ) : Continuous fun ξ => F.K (φ + line.shift ξ ψ) := by
  obtain ⟨k, l⟩ := exists_nat_ge (mass ψ + mass ψ)
  refine Metric.continuous_iff.2 fun z ε hε =>
    (Metric.continuous_iff.1 (c.continuous_tr (c.K k ψ)) z _ (mul_pos F.width_pos hε)).imp fun δ h => ⟨h.1, fun u d => ?_⟩
  refine lt_of_mul_lt_mul_left ((F.dist_K_le (p.add (q.shift u)) (p.add (q.shift z))).trans_lt (lt_of_eq_of_lt ?_ (h.2 u d))) F.width_pos.le
  rw [← c.K_shift q, ← c.K_shift q, Curve.K, Curve.K, Curve.Div.dist_K _ _ ((Curve.Div.mass_sup_le ..).trans
    (by simpa [c.mass_graph (q.shift _), mass] using l)), c.dist_graph (q.shift _) (q.shift _)]
  simp [dist₁]

end SmoothCurve
end GaussianFoundations.Moduli
