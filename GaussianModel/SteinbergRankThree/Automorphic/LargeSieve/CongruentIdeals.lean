import GaussianModel.SteinbergRankThree.Automorphic.LargeSieve.Basic

noncomputable section

namespace SteinbergRankThree.Analysis.Sieve

open NumberField Finset ComplexConjugate
open FractionalIdeal (spanSingleton)
open scoped Classical nonZeroDivisors

variable {F : Type} [Field F] [NumberField F] {𝔮 𝔪 𝔫 𝔡 𝔞 : Ideal (𝓞 F)} {γ : F} {k : (InfinitePlace F → ℝ) → ℂ}

theorem Links.ne_zero (h : Links 𝔮 𝔪 𝔫 γ) (m : 𝔪 ≠ ⊥) : γ ≠ 0 := by rintro rfl; simpa [m] using h.1.symm

@[simp] theorem links_one : Links 𝔮 𝔪 𝔫 1 ↔ 𝔪 = 𝔫 := by simp [Links, FractionalIdeal.coeIdeal_inj, FractionalIdeal.zero_le, eq_comm]

end SteinbergRankThree.Analysis.Sieve
