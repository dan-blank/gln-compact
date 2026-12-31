import GaussianModel.SteinbergRankThree.Frobenius.LocalAction
import GaussianModel.SteinbergRankThree.Frobenius.LocalInequality.Sequences

namespace SteinbergRankThree.Frobenius
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Hodge Unif
noncomputable section

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓕 : Functions W σ} (𝒞 : 𝓕.Classes)

structure Reduction (x : Prime W) (ε : ℝ) where
  M : Type
  [monoid : CommMonoid M]
  [action : MulDistribMulAction x.unif.group M]
  𝒦 : Calculus x.unif M (C := Cone 𝒞.V.Cl) 𝒞.H
  plain : LocalActionSystems 𝒞 x →* M
  plain_smul (g : x.unif.group) (X) : plain (g • X) = g • plain X
  cls_plain (X) : 𝒦.cls (plain X) = 𝒞.V.cls X.1
  act_eq (g) : 𝒦.act g = 𝒞.act (x.pair g)⁻¹
  ρ : M → ℝ
  radius : 𝒦.IsRadius ρ
  congruence (X Y) : ρ (X * x.unif.S • plain Y) = ρ (X * plain Y)
  upper {X} {ξ : 𝒞.V.Cl} : Stable x.unif.K X → 𝒦.cls X = ξ → ρ X ≤ (1 + ε) * √((ξ + (ε * ρ X) • 𝒞.H) ⬝ (ξ + (ε * ρ X) • 𝒞.H))

attribute [instance] Reduction.monoid Reduction.action

def HasReductions (l : Filter (Prime W)) : Prop := ∀ ε > (0 : ℝ), ∀ X : Fin 4 → Sys 𝓕.Fn, (∀ j, 𝒞.Good (X j)) →
  ∃ n > 0, ∃ P, 𝒞.Good P ∧ 𝒞.V.cls P ≤ (ε * (n : ℕ)) • 𝒞.H ∧ ∀ᶠ x in l, ∃ R : Reduction 𝒞 x ε,
    ∀ j (Y : LocalActionSystems 𝒞 x), Y.1 = X j ^ n * P → n * (√(𝒞.V.cls (X j) ⬝ 𝒞.V.cls (X j)) - ε) ≤ R.ρ (R.plain Y)

variable {𝒞} {l : Filter (Prime W)} {X T : Sys 𝓕.Fn} {ξ ζ : 𝒞.V.Cl} {t : ℝ}

variable (h : HasReductions 𝒞 l) (large : Tendsto Prime.p l atTop)
include h large

end
end SteinbergRankThree.Frobenius
