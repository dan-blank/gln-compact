import GaussianModel.Foundations.Moduli.PrimeMultiplicityOne.Module
import GaussianModel.Foundations.Moduli.Regular.Tame
import GaussianModel.Foundations.Moduli.Regular.Limit

namespace GaussianFoundations.Moduli.Once
open Lin.Sub Filter Topology Galois Sheaf Places MeasureTheory Set GaussianFoundations.Flow SmoothCurve
variable {L : Lin} [World L] [Sheaves L] [Places L] (c : SmoothCurve L) {v : L.Place} {J : L.Place → ℝ} {φ ψ : line → ℝ} {a b r Λ t : ℝ}

theorem exists_bump (p : 0 < r) : ∃ β, c.Tame β ∧ ∫ ξ, β ξ = 1 ∧ tsupport β ⊆ Icc (-r) r := by
  obtain ⟨A, h, s, m⟩ := c.square.energy.exists_mass_one (U := line.pos ⁻¹' Icc (-r) r)
    (line.continuous_pos.continuousAt.preimage_mem_nhds (Icc_mem_nhds (by simpa) (by simpa)))
  exact ⟨fun ξ => A (line.real ξ), c.tame_iff.2 h, (integral_onLine A).symm.trans m,
    closure_minimal (fun ξ z => s (subset_tsupport A z)) isClosed_Icc⟩

variable {c} {Ω : Lin} [Tensor Ω] {j : SitedFieldEmbedding (Fib v) Ω} {y : c.Valued Ω}

theorem not_le_of_inf {k : ℕ} (p : IsProfile φ) (q : IsProfile ψ) (d : ∀ z, φ z ≠ 0 → ψ z = 0) (m : 0 < ∫ z, ψ z) (l : ∫ z, φ z < k)
    (e : y (c.K k φ ⊓ c.K k ψ) = y (c.K k φ) ⊓ y (c.K k ψ)) : ¬y (c.K k φ) ≤ y (c.K k ψ) := fun h => by
  have s : φ ⊔ ψ = φ + ψ := funext fun z => by by_cases h : φ z = 0 <;> simp [h, d z, p.1 z, q.1 z]
  have r := congrArg rk e
  rw [inf_eq_left.2 h, ← c.K_sup p q, s, y.rk_eq (c.alg_K _ _), y.rk_eq (c.alg_K _ _), c.rk_K p, c.rk_K (p.add q), integral_add' p.2 q.2] at r
  grind

namespace IsEigenvalue
variable (h : IsEigenvalue c v J φ j y)
include h

theorem free (A : c.IsAtom Λ t J) : c.Free (Λ - 2) y := fun u ⟨p, l⟩ m => by
  obtain ⟨τ, m, lo, hi⟩ : ∃ τ, line.real τ ∈ c.periods y ∧ 1 ≤ τ ∧ τ < 1 + u :=
    ⟨⌈1 / u⌉₊ * u, line.real_nat_mul .. ▸ pow_mem m _, (div_le_iff₀ p).1 (Nat.le_ceil _),
      (mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (by positivity)) p).trans_eq (by field_simp)⟩
  obtain ⟨β, b, one, s⟩ := exists_bump c (r := 1 / 4) (by simp)
  have b' := b.shift τ
  have s' : tsupport (fun ξ => β (ξ - τ)) ⊆ Icc (τ - 1 / 4) (τ + 1 / 4) :=
    closure_minimal (fun ξ z => by have := s (subset_tsupport β z); grind) isClosed_Icc
  have one' := (integral_sub_right_eq_self β τ).trans one
  refine not_le_of_inf (k := 3) b.profile b'.profile (fun z n => by_contra fun n' => ?_) (one_pos.trans_eq (mass_onLine.trans one').symm)
    ((mass_onLine.trans one).trans_lt (by simp)) (h.inf (c.alg_K _ _) (b.bdl 3) (c.alg_K _ _) (b'.bdl 3) ?_) ?_
  · linarith [(s (subset_tsupport β n)).2, (s (subset_tsupport β n')).1]
  · refine (A.apart (k := 3) b b' (fun ξ i ξ' i' => ?_) (by rw [one, one']; norm_num)).mono fun v e z => le_antisymm (le_top.trans (e z).ge) (Lax.sup_le ..)
    have := s i; have := s' i'; grind
  · rw [onLine_shift, c.K_shift b.profile, m _ (c.alg_K _ _)]

end IsEigenvalue
end GaussianFoundations.Moduli.Once
