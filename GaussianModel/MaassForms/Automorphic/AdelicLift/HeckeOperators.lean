import GaussianModel.MaassForms.Automorphic.AdelicLift.LiftToEdges
import GaussianModel.MaassForms.Automorphic.AdelicLift.SelbergOperators
import GaussianModel.MaassForms.Automorphic.LSeries.Fourier

noncomputable section
namespace Maass.Automorphic.Lift
open Adelic UpperHalfPlane MeasureTheory Finset Series
open scoped MatrixGroups
variable {ℓ : ℕ} [Fact ℓ.Prime] {M N p : ℕ} {E : Type} [AddCommGroup E]

theorem sum_periodic {F : ℤ → E} (h : Function.Periodic F p) {c : ℤ} (k : IsCoprime c p) : ∑ b ∈ range p, F (c * b) = ∑ b ∈ range p, F b := by
  obtain _ | p := p
  · rfl
  have e (n : ℤ) : F n = F (n : ZMod (p + 1)).val := by rw [ZMod.val_intCast, Int.emod_def, mul_comm]; exact (h.sub_int_mul_eq _).symm
  have s (f : ℕ → E) : ∑ b ∈ range (p + 1), f b = ∑ b : ZMod (p + 1), f b.val := sum_range f
  rw [s, s]
  exact Fintype.sum_equiv (ZMod.unitOfIsCoprime c k).mulLeft _ _ fun b => by rw [e]; simp

def heckeSum (p : ℕ) (f : ℍ → E) (z : ℍ) : E := f (pt (p * z.re) (p * z.im)) + ∑ b ∈ range p, f (pt ((z.re + b) / p) (z.im / p))

theorem hecke_eq (h : p.Prime) (n : ¬p ∣ N) (f z) : Statement.hecke N p f z = heckeSum p f z / √p := by
  have := h.pos
  rw [Statement.hecke, h.divisors, filter_true_of_mem (by simp [h.coprime_iff_not_dvd, n, this]), sum_pair h.ne_one.symm, sum_range_one, heckeSum]
  congr! 3 with b
  · exact ofComplex_eq_pt (by positivity) (by apply Complex.ext <;> simp)
  · exact congrArg f (ofComplex_eq_pt (by positivity) (by apply Complex.ext <;> simp [this.ne']))

theorem upper_smul (x : ℝ) (z : ℍ) : upper x • z = x +ᵥ z := by ext; simp [coe_specialLinearGroup_apply, add_comm]

theorem J_J (z : ℍ) : J • J • z = z := by rw [← mul_smul, ← sq, J_sq, one_smul]

end Maass.Automorphic.Lift
