import ArtinConjecture.SolubleLayers.LinearMethod.Blocks.HolomorphicPolynomials
import ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Sections
import ArtinConjecture.SolubleLayers.LinearMethod.Blocks.UniversalCharacter
import ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VectorBundleRank
import ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilReciprocity
import ArtinConjecture.SolubleLayers.LinearMethod.WeightLemmas
import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.PrincipalUnits
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.Multivectors.AnalyticCoordinates
open Chars Blk
open P (padicLogarithm)
variable {p : ℕ} [Fact p.Prime]

theorem card_cmType (K : PField p) [FiniteDimensional ℚ_[p] K] [HasQuad K] (t) : (cmType K t).card = Module.finrank ℚ_[p] K / 2 := by
  classical
  obtain ⟨w, hw⟩ := deg_surjective (p := p) 1
  have le (t) : (cmType K t).card ≤ (cmType K !t).card := Finset.card_le_card_of_injOn (gal w).toAlgHom.comp (fun σ h => by
    obtain ⟨v, hv⟩ := exists_weil_emb σ
    have := side_eq (σ := (gal w).toAlgHom.comp σ) (w := w * v) fun x => by rw [map_mul]; exact congrArg (gal w) (hv x)
    simpa [cmType, this, side_eq hv, hw] using h) fun σ _ τ _ h => AlgHom.ext fun x => (gal w).injective congr($h x)
  have e := (cmType K t).card_add_card_compl
  rw [show (cmType K t)ᶜ = cmType K !t by ext; simp [cmType, Bool.eq_not], AlgHom.card] at e
  have a := le t; have b := le !t
  rw [Bool.not_not] at b; omega

variable {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {X C A : Type}
  [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  [NormedAlgebra C A] [FiniteDimensional C A] [IsLocalRing A] {M : Submonoid (X → C)} {U : Set X} {δ : X → Kˣ →ₜ* Aˣ}

end ArtinSoluble.L.Multivectors.AnalyticCoordinates
