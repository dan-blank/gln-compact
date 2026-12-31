import AutomorphicForms.GeneralLinear.RankinSelbergDefinitions.Defs

open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Regular
abbrev Lists (k : Type) [Field k] [NumberField k] : Type := RamanujanSelberg.Pl k → Multiset ℂ
variable {k : Type} [Field k] [NumberField k]

def Factor (a : ℂ → ℂ) : Prop := Differentiable ℂ a ∧ ∃ T : ℝ, ∀ s : ℂ, T < |s.im| → a s ≠ 0
def monic (a : Multiset ℂ) : ℂ[X] := (a.map fun z : ℂ => X - C z).prod
def Power (v : RamanujanSelberg.Pl k) (a : ℕ) (σ : Gal(AlgebraicClosure k/k)) : Prop :=
  ∃ P : Ideal (𝓞 (AlgebraicClosure k)), P.IsPrime ∧ P.LiesOver v.asIdeal ∧ ∀ x, σ • x - x ^ a ∈ P
def Denom (β : Lists k) : Prop := ∃ B : ℕ, ∀ᶠ v : RamanujanSelberg.Pl k in cofinite, ∀ (p : ℕ) [Fact p.Prime] (ι : PadicAlgCl p ≃+* ℂ),
  ∀ z ∈ β v, ‖ι.symm ((RamanujanSelberg.q v : ℂ) ^ B * z)‖ ≤ 1
def Size (β : Lists k) : Prop := ∀ σ : ℂ ≃+* ℂ, ∃ B : ℕ, ∀ᶠ v : RamanujanSelberg.Pl k in cofinite, ∀ z ∈ β v, ‖σ z‖ ≤ RamanujanSelberg.q v ^ B
structure Arith (n : ℕ) (β : Lists k) : Prop where
  iso : ∀ (p : ℕ) [Fact p.Prime], Nonempty (PadicAlgCl p ≃+* ℂ)
  rat : ∃ M : Subfield ℂ, FiniteDimensional ℚ M ∧ ∀ᶠ v in cofinite, (β v).card = n ∧ ∀ j, (monic (β v)).coeff j ∈ M
  denom : Denom β
  size : Size β
  gal : ∀ ι : PadicAlgCl 2 ≃+* ℂ, ∃ r : Gal(AlgebraicClosure k/k) →* GL (Fin n) (PadicAlgCl 2), Continuous r ∧
    ∀ᶠ v : RamanujanSelberg.Pl k in cofinite, ∀ σ, (Power v 1 σ → r σ = 1) ∧
      (Power v (Ideal.absNorm v.asIdeal) σ → (r σ⁻¹).val.charpoly.map (ι : PadicAlgCl 2 →+* ℂ) = monic (β v))
end GeneralLinearForms.Regular
