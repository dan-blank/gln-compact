import ArtinConjecture.SolubleLayers.SelmerGroups.Bundles.DimensionCount
import ArtinConjecture.SolubleLayers.SelmerGroups.Lines.GaloisNumbers

namespace ArtinSoluble.Bundle

open Matrix Lines MatRep Module

variable {p : ℕ} [Fact p.Prime] {ι σ ν A κ R : Type} [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι] [Fintype σ] [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  [Field κ] [Algebra A κ] [CommRing R] [Algebra A R] {K : LimitField p} {ρ : MatRep K.toSubgroup ν κ} {E : ImagQuad p}
  {S Z Z₁ : Set (Place p)} {Q : ι → Marked p} {ℓ : ι → ν → κ} {h : K.toSubgroup → ν → κ}

theorem finiteDimensional_selmerCocycles (hL : ρ.Lined A E S Z Q ℓ) (Z₁) : FiniteDimensional κ (ρ.selmerCocyclesTrivialOn A (S ∪ primes K Q) Z₁) :=
  finiteDim hL.bal.le (level hL.bal.level Q) (hL.rep.mono Set.subset_union_left) inf_le_left

theorem finrank_selmer_add_finrank_coboundaries (hL : ρ.Lined A E S Z Q ℓ) (Z₁) : finrank κ (ρ.SelmerClasses A (S ∪ primes K Q) Z₁) +
    finrank κ (LinearMap.range (cobd ρ.lin)) = finrank κ (ρ.selmerCocyclesTrivialOn A (S ∪ primes K Q) Z₁) := by
  have := finiteDimensional_selmerCocycles hL Z₁
  rw [← rank_nullity (ρ.selmerCocyclesTrivialOn A (S ∪ primes K Q) Z₁) (LinearMap.range (cobd ρ.lin)).mkQ, Submodule.ker_mkQ,
    inf_eq_right.2 ((hL.rep.mono Set.subset_union_left).range_cobd_le Z₁)]; rfl

theorem finrank_lineSpace (hL : ρ.Lined A E S Z Q ℓ)
    (hk : ∀ h ∈ ρ.selmerCocyclesTrivialOn A (S ∪ primes K Q) Z₁, sf K Q ℓ h = 0 → h ∈ LinearMap.range (cobd ρ.lin)) :
    finrank κ (ρ.lineSpace A S Z₁ Q ℓ) = finrank κ (ρ.SelmerClasses A (S ∪ primes K Q) Z₁) := by
  have := finiteDimensional_selmerCocycles hL Z₁
  have a := rank_nullity (ρ.selmerCocyclesTrivialOn A (S ∪ primes K Q) Z₁) (sf K Q ℓ)
  have b : ρ.selmerCocyclesTrivialOn A (S ∪ primes K Q) Z₁ ⊓ LinearMap.ker (sf K Q ℓ) = LinearMap.range (cobd ρ.lin) :=
    le_antisymm (fun h hh => hk h hh.1 hh.2) (le_inf ((hL.rep.mono Set.subset_union_left).range_cobd_le Z₁)
      (by rintro _ ⟨x, rfl⟩; exact hL.sf_coboundary_eq_zero x))
  rw [b, ← finrank_selmer_add_finrank_coboundaries hL] at a
  exact Nat.add_right_cancel a

variable (hL : ρ.Lined A E S Z Q ℓ) (hk : ρ.IsBundlePoint A S Q ℓ)
include hL hk

end ArtinSoluble.Bundle
