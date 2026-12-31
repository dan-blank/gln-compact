import GaussianModel.TensorProducts.Zeros.VonKoch
import GaussianModel.AllRanks.CuspForms.RankOne
import GaussianModel.AllRanks.CuspForms.Tempered
import GaussianModel.AllRanks.CuspForms.Dual
import GaussianModel.Ramanujan.BaseChange.ConstantTerm.LocalMatrices

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianTensorProducts.Zeros
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Grand.Cusp
open FormsOfAllRanks.Statement (Eigenform)
open Statement (Primes)
open scoped ComplexConjugate

variable {n : ℕ} (f : Eigenform n ℚ) {χ a : Primes → ℂ}

def characters : Submonoid (Primes → ℂ) where
  carrier := {χ | ∃ ω : Idele ℚ →ₜ* Circle, (∀ a, ω (GaussianFoundations.Ideles.diag a) = 1) ∧ ∀ᶠ p in cofinite, ∀ u, Valued.v u.1 = WithZero.exp (-1 : ℤ) → ω (atFin p u) = χ p}
  one_mem' := ⟨1, by simp, .of_forall fun _ => by simp⟩
  mul_mem' := fun ⟨ω, a, b⟩ ⟨ω', a', b'⟩ => ⟨ω * ω', by simp [a, a'], (b.and b').mono fun _ h u e => by simp [h.1 u e, h.2 u e]⟩

def forms : Set (Primes → ℂ) := {a | ∃ n ≥ 2, ∃ f : Eigenform n ℚ, ∀ᶠ p in cofinite, ∑ j, f.α p j = a p}

def algebra : Subalgebra ℂ (Primes → ℂ) := Algebra.adjoin ℂ (characters ∪ forms)

end GaussianTensorProducts.Zeros
