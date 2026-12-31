import ArtinConjecture.GaloisFields.Statements.ChainIndependence.SmallRemainder
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HomologyChange
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinSoluble

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem boundarySimplex_mono (X : Setup K N) {c₁ c : ℝ} (h : c₁ ≤ c) (s : Finset X.Z) (hs : X.Bdc c₁ s) : X.Bdc c s := by
  obtain ⟨a, ha, v, hv, hl, hy⟩ := hs
  exact ⟨a, ha, v, hv, hl, fun y hy' => lt_of_lt_of_le (hy y hy') h⟩

theorem short_mono (X : Setup K N) {c₁ c : ℝ} (h : c₁ ≤ c) (z : X.Z) (hs : X.Short c₁ z) : X.Short c z := by
  obtain ⟨v, hv, hl, hy⟩ := hs
  exact ⟨v, hv, hl, lt_of_lt_of_le hy h⟩

theorem isFund_mono (X : Setup K N) (o : Fin (Fintype.card X.ι) ≃ X.ι) {c₁ c : ℝ} (h : c₁ ≤ c)
    (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) (hf : X.IsFund o c₁ ch) : X.IsFund o c ch := by
  obtain ⟨h1, h2, h3⟩ := hf
  exact ⟨h1, fun e f hinv hb => h2 e f hinv (fun t ht => hb t (boundarySimplex_mono X h _ ht)),
    fun D hD f hcont hinv hs => h3 D hD f hcont hinv (fun z hz => hs z (short_mono X h z hz))⟩

theorem sum_sub {α γ : Type} [CommRing γ] (A B : α →₀ ℤ) (G : α → γ) :
    ∑ σ ∈ (A - B).support, ((A - B) σ : γ) * G σ =
      ∑ σ ∈ A.support, (A σ : γ) * G σ - ∑ σ ∈ B.support, (B σ : γ) * G σ := by
  have := Finsupp.sum_sub_index (f := A) (g := B) (h := fun σ (a : ℤ) => (a : γ) * G σ)
    (by intro a b₁ b₂; push_cast; ring)
  simpa [Finsupp.sum] using this

end ArtinGaloisProofs.HomologyChange
