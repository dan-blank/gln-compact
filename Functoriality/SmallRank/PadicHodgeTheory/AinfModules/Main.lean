import Functoriality.SmallRank.PadicHodgeTheory.AinfModules.Spanning
import Functoriality.SmallRank.PadicHodgeTheory.AinfModules.PhiModules

open PadicHodge
namespace PerfectRingCohomology.PhiModuleAlgebra
universe u
variable {p : ℕ} [Fact p.Prime]
theorem box {n : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n} {d : ℤ} (h : IsCrystallineWithWeights H ρ (Set.Ici 0))
    (h' : IsCrystallineWithWeights H ρ {i | -(i + -d) ∈ Set.Ici 0}) : IsCrystallineWithWeights H ρ (Set.Icc 0 d) :=
  ⟨h.1, fun γ i hi => ⟨h.2 γ i hi, by have : 0 ≤ -(i + -d) := h'.2 γ i hi; omega⟩⟩
theorem almostFG_iff_of_almostIso {N : Type*} {N' : Type*} [AddCommGroup N] [Module (Ainf p) N] [AddCommGroup N']
    [Module (Ainf p) N'] {f : N →ₗ[Ainf p] N'} (hf : IsAlmostIso p f) (hp : ∀ y : N', (p : Ainf p) • y = 0)
    (ht : ∃ k, ∀ y : N', tm (pb p) ^ k • y = 0) : IsAlmostFinitelyGenerated p (Ainf p) N ↔ IsAlmostFinitelyGenerated p (Ainf p) N' :=
  ⟨serre.quot N N' f fun x hx => (hf x hx).2, serre.sub N N' f hp ht fun x hx => (hf x hx).1⟩
end PerfectRingCohomology.PhiModuleAlgebra
