import GaussianModel.AllRanks.ShtukaField.FrameComparison

noncomputable section
namespace FormsAsCovers.Powers.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass Grand Filter Topology

variable {K F Ω Ω' : Lin} [Tensor K] [Tensor F] [Tensor Ω] [Tensor Ω'] {𝒲 : Ultrafilter ℕ} {J J' ι : Type} [Fintype J] [Fintype J'] [Finite ι] {ε : ℝ}

def IsValue (p : SitedFieldEmbedding F (FieldUltrapower 𝒲 K)) (ε : ℝ) (X : F.Sub ι) (Y : K.Sub ι) : Prop := ∀ C : K.Sub ι, rk (p X ⊓ udiag 𝒲 K C) ≤ rk (Y ⊓ C) + ε

def IsUniform (p : SitedFieldEmbedding F (FieldUltrapower 𝒲 K)) : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] (X : F.Sub ι), ∃ Y : ℕ → K.Sub ι, ulim 𝒲 Y = p X ∧ ∀ ε > 0, ∀ᶠ ω in 𝒲, IsValue p ε X (Y ω)

variable {p : SitedFieldEmbedding F (FieldUltrapower 𝒲 K)} {b : SitedFieldEmbedding K Ω} {e : J → SitedFieldEmbedding F Ω} {b' : SitedFieldEmbedding K Ω'} {e' : J → SitedFieldEmbedding F Ω'}

theorem IsValue.mono {X : F.Sub ι} {Y δ} (h : IsValue p ε X Y) (l : ε ≤ δ) : IsValue p δ X Y := fun C => by grw [h C, l]

def Keeps (p : SitedFieldEmbedding F (FieldUltrapower 𝒲 K)) (α : SitedFieldEmbedding F F) (β : SitedFieldEmbedding K K) : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] (X : F.Sub ι) (C), rk (p (α X) ⊓ udiag 𝒲 K (β C)) = rk (p X ⊓ udiag 𝒲 K C)

end FormsAsCovers.Powers.Canonical
