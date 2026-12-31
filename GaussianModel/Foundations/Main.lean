import GaussianModel.Foundations.RiemannHypothesisAndCodes
import GaussianModel.Foundations.Galois.Main
import GaussianModel.Foundations.Integers.Nonvacuity
import GaussianModel.Foundations.LargeExtensions.Splitting.Completion
import GaussianModel.Foundations.LargeExtensions.Splitting.AlgebraicSubspaces
import GaussianModel.Foundations.LargeExtensions.Splitting.Twist

namespace GaussianFoundations.Main
open Galois

theorem theorem1 (K : Lin) [Tensor K] [Complete K] (rich : (⊤ : SubField K).Rich) :
    ∃ (L : Lin) (_ : Tensor L) (_ : Complete L) (i : SitedFieldEmbedding K L), i.IsLargest ∧
      (∀ (M : Lin) [Tensor M] [Complete M] (j : SitedFieldEmbedding K M), j.IsLargest → ∃ τ : SitedFieldEmbedding M L, τ.Surjective ∧ τ.comp j = i) ∧
      (∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : CompactSpace G) (_ : T2Space G)
        (ρ : Galois.Action G L), ρ.Faithful ∧ ρ.fixed = i.range ∧
          Set.BijOn (fun H : Subgroup G => ρ.fixedBy H) {H | IsClosed (H : Set G)} {F | i.range ≤ F}) ∧
      ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
        [MeasurableSpace G] [BorelSpace G] (c : Label K G) (S g), c.IsCocycle S g → ∃ u : Label L G, u.Solves (c.image i.toEmb) S g :=
  theorem_1 K rich

open Integers Filter Topology

theorem cyclotomic {N : ℕ} (n : N ≠ 0) : ∃ (L : Lin) (_ : World L) (_ : Sheaves L) (_ : Places L) (_ : Integers.Large L) (Θ : Integers.Theta L)
    (Z Z' : Flow) (q : Ideles.Onto ℚ Z) (M : Cover Θ Z') (i : Z' →ₜ* Z), (∀ u, q.map u = 1 → u ∈ Ideles.U ℚ N) ∧ Finite Z.ker ∧ Z'.Lie ∧
      Function.Bijective i ∧ (∀ u, Z.pos (i u) = Z'.pos u) ∧ ∀ Fr : ℕ → Z', (∀ p, Z'.pos (Fr p) = Real.log p) →
        Tendsto (fun p => placesOver Θ.primes p {v | ¬∃ u ∈ M.act.periods v, IsConj (Fr p) u}) cofinite (𝓝 0) →
          HoldsForMostPlaces Θ.primes fun x => i (Fr x.1) = q.map (Ideles.primeClass (GaussianFoundations.Theta.ratPrimes x.1).1) := Integers.cyclotomic n

end GaussianFoundations.Main
