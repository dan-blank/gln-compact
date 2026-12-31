import ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasure.Statement
import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.StandardCover.Defs
import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.KatzMeasures.OrdinaryPlaces
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.UnramifiedClosure
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ClassNumber.Different

set_option autoImplicit false

noncomputable section
open NumberField IsDedekindDomain Filter Topology Function
open ArtinSoluble.Z.K (Induces)
open ArtinSoluble.C.Rec (Emb)
open ArtinSoluble.C.Rec.LF
open ArtinSoluble.C.Zeta.TateFactorsClassNumber.Lat (IsCompl)

namespace ArtinAllFieldsLemmas.CompletionEmbeddings

variable {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {k : Type} [Field k] [NumberField k] {w : ArtinAllFieldsProofs.Z.FinitePlaceType k}

theorem induces_mem_phi {E : Type} [Field E] [NumberField E] {ιE : E →+* ℂ} (hs : ArtinAllFieldsProofs.Z.Std ι E ιE) [Algebra E k]
    (hw : w ∈ ArtinAllFieldsProofs.Z.P ι E ιE k) {σ : k →+* ℂ} (hσ : Induces ι σ w) : σ ∈ ArtinAllFieldsProofs.Z.Φ E ιE k := by
  obtain ⟨σ₀, h₀, i₀⟩ := hw
  simp only [ArtinAllFieldsProofs.Z.Φ, Finset.mem_filter, Finset.mem_univ, true_and] at h₀ ⊢
  classical
  by_contra ne
  have hne : ComplexEmbedding.conjugate ιE ≠ ιE := fun q => by
    have := hs.imag
    exact InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex (InfinitePlace.mk ιE))
      (InfinitePlace.isReal_mk_iff.2 (ComplexEmbedding.isReal_iff.2 q))
  have two : σ.comp (algebraMap E k) = ComplexEmbedding.conjugate ιE := by
    by_contra q
    have h3 : ({ιE, ComplexEmbedding.conjugate ιE, σ.comp (algebraMap E k)} : Finset (E →+* ℂ)).card = 3 :=
      Finset.card_eq_three.2 ⟨_, _, _, Ne.symm hne, Ne.symm ne, Ne.symm q, rfl⟩
    have := Finset.card_le_univ ({ιE, ComplexEmbedding.conjugate ιE, σ.comp (algebraMap E k)} : Finset (E →+* ℂ))
    rw [h3, Embeddings.card, hs.quad] at this
    omega
  obtain ⟨x, h1, h2⟩ := hs.split
  have m : algebraMap (𝓞 E) (𝓞 k) x ∈ w.asIdeal := (i₀ _).2 (by rw [← h₀] at h1; exact h1)
  have := (hσ _).1 m
  rw [← two] at h2
  exact h2.not_gt this

end ArtinAllFieldsLemmas.CompletionEmbeddings
