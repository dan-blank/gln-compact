module
public import AbcConjecture.NumberFields.ThetaHeights.JetSections.SmoothFamilies

@[expose] public section

namespace AbcNumberFields.ThetaHeights.Section

open MvPolynomial

def Datum.Marking.RankBound {g n n' : ℕ} {ι B S R K J L : Type} [CommRing B] [CommRing S]
    [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] {𝒟 : Datum g n n' ι B S R K}
    (μ : 𝒟.Marking J L) (r : ℕ) : Prop :=
  ∀ (z : Fin (r + 1) → 𝒟.sections n) (γ : Fin (r + 1) → L),
    (Matrix.of fun i j => μ.form (γ i) (𝒟.differential (z j))).det = 0

end AbcNumberFields.ThetaHeights.Section
