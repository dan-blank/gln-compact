import ArtinConjecture.AllFieldsProofs.Selmer.DualCocycleStabilization.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.TorsionSubmoduleDescendingChain
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal ArtinAllFieldsProofs.EventuallyVersal Matrix
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

abbrev GammaSubgroupOf (D : Setting p) : Subgroup D.K.G := D.Γ.subgroupOf D.K.G

theorem conj_mem_gammaSubgroupOf {D : Setting p} (g : D.K.G) (x : D.K.G) (hx : x ∈ GammaSubgroupOf D) : g * x * g⁻¹ ∈ GammaSubgroupOf D := by
  rw [Subgroup.mem_subgroupOf] at hx ⊢
  exact Γ_conj g.2 hx

variable {D : Setting p} {Z : Set (Place p)} {j : ℕ} {y : Arc p n}

end ArtinAllFieldsProofs.TorsionSubmoduleDescendingChain
