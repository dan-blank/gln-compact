import GaussianModel.SteinbergRankThree.Frobenius.Radius.Lifts
import GaussianModel.SteinbergRankThree.Frobenius.Radius.Inertia
import GaussianModel.SteinbergRankThree.Frobenius.LimitOverPrimes

namespace SteinbergRankThree.Frobenius.Radius
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Gauss Hodge
open scoped NNReal
noncomputable section

variable {F : Lin} [Tensor F] {k : SubField F} {B : Fibre k} {ζ : B.Pt} {s t e : ℝ}

variable (ζ) in
def Near (l : Filter (Set (B.Arc × ℝ≥0))) : Prop := ∀ O ∈ 𝓝 ζ.type, ∀ᶠ h in l, ∀ p ∈ h, p.1.type ∈ O ∧ p.1.centre.type ∈ O

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓕 : Functions W σ} {𝒞 : 𝓕.Classes} {x : Prime W}
  {η : Valuation 𝒞 x} {I : Type} {old : I → SitedFieldEmbedding 𝓕.Fn F} (ℒ : ∀ i, Link η (old i) ζ) (l : Filter (Set (B.Arc × ℝ≥0))) {X Y : η.Metric}

def Packs (X : η.Metric) (s : ℝ) : Prop :=
  0 ≤ s ∧ ∀ e > 0, ∀ᶠ n : ℕ in atTop, ∀ i, ∀ g ∈ inertia η, ∀ U, (ℒ i).Reps (g • X) U → ∀ᶠ h in l, GeneratesAndVanishes ζ h (U ^ n) (n * s) e

def ρ (X : η.Metric) : ℝ := sSup {s | Packs ℒ l X s}

variable {l} (near : Near ζ l)
include near

variable [Inhabited I] (bdd : ∀ X, BddAbove {s | Packs ℒ l X s})
include bdd

end
end SteinbergRankThree.Frobenius.Radius
