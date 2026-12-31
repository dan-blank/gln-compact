import Functoriality.SmallRank.Lattices.HeckeHeights.Statement
import Functoriality.SmallRank.AutomorphicForms.ConstantTerms.HeckeActionStatement

namespace CellEstimates.MirabolicSeriesAndConstantTerms
open CellEstimates.ExpPolynomialsAndLatticeHeights MeasureTheory

def LatticeHeightLogNormBound : Prop :=
  ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [Module.Free ℤ O] [Module.Finite ℤ O]
    (K : Type) [Field K] [Algebra O K] [IsFractionRing O K]
    (V : Type) [AddCommGroup V] [Module O V] [Module K V] [IsScalarTower O K V]
    (𝔼 : Type) [NormedAddCommGroup 𝔼] [InnerProductSpace ℝ 𝔼] (ι₀ : V →+ 𝔼), IsMetric ι₀ →
    ∀ (n : ℕ) (Λ₀ : Submodule O V), Λ₀.FG → Module.finrank O Λ₀ = n →
    (∀ j ≤ n, ∃ x, IsGreatest (degs ι₀ Λ₀ j) x) →
    ∃ c : ℝ, ∀ (ι : V →+ 𝔼) (T : 𝔼 ≃ₗ[ℝ] 𝔼) (t : ℝ) (M : ℕ) (Λ : Submodule O V),
      (∀ x, ι x = T (ι₀ x)) → 1 ≤ t → (∀ x, ‖T x‖ ≤ t * ‖x‖) → (∀ x, ‖T.symm x‖ ≤ t * ‖x‖) →
      0 < M → Λ.FG → Module.finrank O Λ = n → (∀ x ∈ Λ₀, M • x ∈ Λ) → (∀ x ∈ Λ, M • x ∈ Λ₀) →
      height ι n Λ ≤ c * (1 + Real.log (t * M)) ∧ |Pol ι n Λ n| ≤ c * (1 + Real.log (t * M)) ∧
        |deg ι Λ| ≤ c * (1 + Real.log (t * M))

def PartialLFunctionPoleRemoval : Prop :=
  ∀ (P I : Type) [Fintype I] (π : I → P) (L : P → ℂ → ℂ) (ch : ℝ → P) (Z f : ℂ → ℂ) (b₀ : ℝ)
    (n k : ℕ), 0 ≤ b₀ → (∀ x, MeromorphicOn (L x) Set.univ) →
    (∀ x (A : ℝ), meromorphicOrderAt (L x) (1 + A) < 0 → x = ch A) →
    (∀ A : ℝ, L (ch A) = fun s => Z (s - A)) → meromorphicOrderAt Z 1 < 0 →
    (∀ s : ℂ, 1 < s.re → AnalyticAt ℂ Z s ∧ Z s ≠ 0) →
    (∀ s : ℂ, 1 + b₀ < s.re → AnalyticAt ℂ f s ∧ f s ≠ 0) →
    let A : ℕ → ℝ := fun j => (b₀ + n + 2) * (j + 1)
    (∃ c : ℝ, ∀ s : ℂ, c < s.re → ∏ i, L (π i) s = f s * ∏ j ∈ Finset.range k, Z (s - A j)) →
    ∃ Sg : Multiset P, Finset.univ.val.map π = Sg + (Multiset.range k).map (fun j => ch (A j)) ∧
      ∀ (C : Type) [AddCancelCommMonoid C] (inv : P → C) (x : C),
        x + ∑ j ∈ Finset.range k, inv (ch (A j)) = ∑ i, inv (π i) → x = (Sg.map inv).sum

end CellEstimates.MirabolicSeriesAndConstantTerms
