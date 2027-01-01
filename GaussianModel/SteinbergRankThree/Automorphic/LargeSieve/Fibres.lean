import GaussianModel.SteinbergRankThree.Automorphic.LargeSieve.Basic

noncomputable section

namespace SteinbergRankThree.Analysis.Sieve.Poisson

open NumberField Finset ComplexConjugate Automorphic.Fourth.Resolve
open GaussianFoundations.Statement.Hecke hiding unitaryComplexCharacter unitaryComplexCharacter_eq absNorm_pos
open Automorphic.Family (Dual expect_hom)
open scoped Classical nonZeroDivisors

variable {F : Type} [Field F] [NumberField F] {𝔮 : Ideal (𝓞 F)} {η : MulChar (𝓞 F ⧸ 𝔮) ℂ} {t : InfinitePlace F → ℝ} {e : InfinitePlace F → ℤ} {ψ φ : Hecke F}

variable (η t e ψ) in
structure Over : Prop where
  modulus : ψ.𝔪 = 𝔮
  frequency : ψ.t = t
  parity : ψ.n = e
  span (a : 𝓞 F) : a ≠ 0 → ψ.χ (.span {a}) = η a * arch t e (a : F)

theorem Over.unique {η' : MulChar (𝓞 F ⧸ 𝔮) ℂ} (h : Over η t e ψ) (k : Over η' t e ψ) : η = η' := DFunLike.ext _ _ fun x => by
  obtain ⟨ν, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨a, z, m⟩ := exists_ne_zero (h.modulus ▸ ψ.ne_bot) ν
  rw [← Ideal.Quotient.eq.2 m]
  exact mul_right_cancel₀ (arch_ne_zero (by simpa)) ((h.span a z).symm.trans (k.span a z))

end SteinbergRankThree.Analysis.Sieve.Poisson
