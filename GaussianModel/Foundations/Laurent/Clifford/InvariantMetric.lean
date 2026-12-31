import GaussianModel.Foundations.Laurent.Clifford.ConjugateFunctions
import GaussianModel.Foundations.Laurent.Clifford.TensorSquareSymbol

namespace GaussianFoundations.Laurent.Clifford
open GaussianFoundations.Lie TensorProduct
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [IsLie G] {j : Irrep G → ℂ}
  {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℝ V] (e : OrthonormalBasis ι ℝ (Alg G)) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (J : Alg G →ₗ[ℝ] V →ₗ[ℝ] V)

noncomputable def first (v w : V) : Alg G := ∑ p, B (J (e p) v) w • e p

noncomputable def second (v w : V) : Alg G ⊗[ℝ] Alg G := ∑ p, ∑ q, B (J (e p) v) (J (e q) w) • e p ⊗ₜ e q

namespace Conjugates
variable {e B J} (c : Conjugates j e B J)
include c

theorem eq' (ρ : Irrep G) (v w) :
    act ρ.hom (second e B J v w) + (1 + j ρ) • diff ρ.hom (first e B J v w) + j ρ • diff ρ.hom (first e B J w v) + B v w • (j ρ * (1 + j ρ)) • 1 = 0 := by
  simpa [first, second, c.symm v] using c.eq ρ v w

theorem star_act (ρ : Irrep G) (v w) : star (act ρ.hom (second e B J v w)) = act ρ.hom (second e B J w v) := by
  rw [second, Finset.sum_comm]; simp [second, c.symm (J _ v)]

variable (z : Subgroup.center G = ⊥) (t : Towers G j)
include z t

theorem real (ρ) : (j ρ).im = 0 := by
  obtain ⟨v, u⟩ := c.unit
  have a : ((trace ρ).map (act ρ.hom (second e B J v v))).im = 0 := Complex.conj_eq_iff_im.1 (((trace ρ).map_star _).symm.trans (by rw [c.star_act]))
  have := congr(((trace ρ).map $(c.eq' ρ v v)).im)
  simp [trace_diff z, a, u, Trace.one] at this
  nlinarith [t.re_nonneg ρ]

theorem first_swap (v w) : first e B J w v = -first e B J v w := eq_neg_of_add_eq_zero_left <| eq_zero_of_diff fun ρ => by
  have a := congrArg star (c.eq' ρ w v)
  simp only [star_add, star_mul', star_smul, c.star_act, star_diff_hom, star_one, star_zero, star_trivial (B w v),
    show star (j ρ) = j ρ from Complex.conj_eq_iff_im.2 (c.real z t ρ)] at a
  refine (smul_eq_zero_iff_right (Complex.ne_zero_of_re_pos (s := 1 + 2 * j ρ) (by simp; linarith [t.re_nonneg ρ]))).1 ?_
  rw [c.symm] at a
  rw [map_add]
  linear_combination (norm := module) c.eq' ρ v w - a

theorem quadratic (ρ : Irrep G) (v w) : act ρ.hom (second e B J v w) = -diff ρ.hom (first e B J v w) - B v w • (j ρ * (1 + j ρ)) • 1 := by
  have := c.eq' ρ v w
  rw [c.first_swap z t v w, map_neg] at this
  linear_combination (norm := module) this

variable {o : V} (unit : B o o = 1)
include unit

theorem scalar (ρ : Irrep G) : act ρ.hom (second e B J o o) = -((j ρ * (1 + j ρ)) • 1) := by
  have : first e B J o o = 0 := by linear_combination (norm := module) (2⁻¹ : ℝ) • c.first_swap z t o o
  simp [c.quadratic z t, this, unit]

end Conjugates
end GaussianFoundations.Laurent.Clifford
