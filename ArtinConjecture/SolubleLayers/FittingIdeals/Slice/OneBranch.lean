import ArtinConjecture.SolubleLayers.FittingIdeals.Slice.UniversalTwist
import ArtinConjecture.SolubleLayers.FittingIdeals.Slice.EulerPolynomials
import ArtinConjecture.SolubleLayers.FittingIdeals.LargeModuli.Nonvanishing
namespace ArtinSoluble.R.Nine
open Polynomial Iwasawa IsLocalRing System

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {S T Q : Set (Place p)} {Λ ν : Type} [CommRing Λ]
  [Fintype ν] [DecidableEq ν] {ρ : MatRep D.GK ν Λ} {E : ImagQuad p}
  [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ] {θ : System D.K.toSubgroup Λ}

theorem good_deep_smul {w : Place p} (h : D.Good w ∧ w.IsDeep D.K) {g : 𝔾 p} (hg : g ∈ D.F) :
    D.Good (g • w) ∧ (g • w).IsDeep D.K :=
  ⟨(D.good_smul hg).mpr h.1, h.2.conj fun x => ⟨fun hx => by simpa [mul_assoc] using D.conj_mem_K (inv_mem hg) hx, D.conj_mem_K hg⟩⟩

theorem pR_subset_of_isGoodModulus (h : D.IsGoodModulus S) : D.pR ⊆ S := Set.union_subset h.pPlaces_subset h.R_subset

end ArtinSoluble.R.Nine
