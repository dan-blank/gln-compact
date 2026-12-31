import ArtinConjecture.GaloisFields.Topology.TwistedChains.LatticeComparison
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TwistedSlabComparison
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.FundamentalChainRealization ArtinGalois.TwistedCoverLabel ArtinSoluble

def TwistedChainSlabIntegral : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N)
  (o : Fin (Fintype.card X.ι) ≃ X.ι) (b : FiniteAdelicGeneralLinear₂ K N) (c : ℝ) (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ),
  X.Std → IsFundT X b o c ch →
  ∀ (D : Set X.Z), X.IsStrictFundamentalDomain D → ∀ f : X.Z → ℂ, (∀ a, ContinuousOn (fun y => f (y, a)) X.cone) →
    (∀ g z, f (X.vertexAction₂ g z) = f z) → (∀ z, ShortT X b c z → f z = 0) →
    ∑ σ ∈ ch.support, (ch σ * X.orient o σ : ℤ) *
      ∫ y in X.openSimplexCone σ ∩ {y | 1 ≤ X.detProduct₂ y * Setup.adet (X.tag σ).out ∧ X.detProduct₂ y * Setup.adet (X.tag σ).out ≤ Real.exp 1},
        f (y, X.tag σ) * (X.detProduct₂ y : ℂ) ^ (-(N : ℂ)) =
    ∫ z in X.slab D, f z * (X.detProduct₂ z.1 : ℂ) ^ (-(N : ℂ)) ∂X.μ

theorem sum_sub_supp {T M : Type} [AddCommGroup M] (a b : T →₀ ℤ) (F : T → ℤ → M)
    (hF : ∀ t x y, F t (x - y) = F t x - F t y) :
    ∑ σ ∈ (a - b).support, F σ ((a - b) σ) = ∑ σ ∈ a.support, F σ (a σ) - ∑ σ ∈ b.support, F σ (b σ) :=
  Finsupp.sum_sub_index hF

end ArtinGaloisProofs.TwistedSlabComparison
