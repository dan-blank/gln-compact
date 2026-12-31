import GaussianModel.Foundations.Statement.CriticalLine
import GaussianModel.Foundations.Hecke.Main

noncomputable section
namespace GaussianFoundations.Statement
open NumberField Complex ComplexConjugate
variable {K : Type} [Field K] [NumberField K]

namespace Hecke

theorem IsXi.re_eq {ψ : Hecke K} {m τ ξ} (h : ψ.IsXi m τ ξ) (rh : ψ.RiemannHypothesisForCharacter) {s} (z : ξ s = 0) : s.re = 1 / 2 := by
  obtain ⟨E, e, k⟩ := h.exists_E
  have le {s} (z : ξ s = 0) : s.re ≤ 1 / 2 := not_lt.1 fun l =>
    mul_ne_zero (pow_ne_zero m (ne_zero_of_re_pos (s := s - τ * I) (by simp; linarith))) (e.riemannHypothesis_iff_ne_zero.1 rh s l) (by rw [k, z, zero_div])
  obtain ⟨ε, symm⟩ := h.symm
  have := le (s := 1 - conj s) (by rw [symm]; simp [z])
  rw [sub_re, one_re, conj_re] at this
  linarith [le z]

end Hecke

end GaussianFoundations.Statement
