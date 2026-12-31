import ArtinConjecture.GaloisFields.Statements.LocallySymmetricSpaces.CompactRepresentatives
set_option autoImplicit false
open NumberField Matrix
open scoped Classical ContDiff
noncomputable section
namespace ArtinGaloisProofs.CuspCutOff
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.StraightSimplexDeRham ArtinGalois.CompactRepresentativeBorel ArtinSoluble

lemma short_mono {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) {c c' : ℝ} (hc : c ≤ c') {z : X.Z}
    (h : X.Short c z) : X.Short c' z := by
  obtain ⟨v, hv, hl, hn⟩ := h
  exact ⟨v, hv, hl, lt_of_lt_of_le hn hc⟩

end ArtinGaloisProofs.CuspCutOff
