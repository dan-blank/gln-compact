module
public import AbcConjecture.NumberFields.ThetaHeights.JetSections.SmoothFamilies

@[expose] public section

namespace AbcNumberFields.ThetaHeights.Section

def Represents : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' r : ℕ) (ι B S R K B' S' R' K' J L σ : Type) [CommRing B]
    [CommRing S] [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [CommRing B'] [CommRing S']
    [CommRing R'] [IsDomain R'] [CommRing K'] [Algebra B' S'] [Algebra R' K'] [CharP R p]
    [CharP R' p] [CharP K' p] [Fintype σ] [DecidableEq σ] (𝒟 : Datum g n n' ι B S R K)
    (𝒟' : Datum g n n' ι B' S' R' K') (φ : 𝒟.TargetMap 𝒟') (μ : 𝒟.Marking J L)
    (μ' : 𝒟'.Marking J L) (u v : R') (f : σ → B) (W : B) (F : WeakFrame ℤ f W) (δ : B → R)
    (ϖ₀ : Fin g → 𝒟.forms) (ϖ : σ → Fin g → 𝒟.forms) (δ' : B → R') (ϖ' : Fin g → 𝒟'.forms)
    (β : Fin r → J) (γ : Fin g ⊕ Fin r → L), Module.rank R' (𝒟'.sections n) ≤ r + 1 →
    μ.Compatible μ' φ u v → IsJet p 𝒟.base 1 δ → 𝒟.HasFrameForms p F δ ϖ₀ ϖ →
    IsJet p (φ.onCoeff.comp 𝒟.base) 1 δ' → φ.HasForms p 1 δ' ϖ' →
      MvPolynomial.eval₂ φ.onCoeff (fun i => δ' (f i)) (μ.polynomial β γ ϖ₀ ϖ) =
        u ^ r * v ^ (g + r) * φ.matrix.det ^ p * φ.onCoeff (𝒟.base W) ^ (p * g) *
          μ'.minorAt (RingHom.id R') β γ fun a => μ'.values (RingHom.id R') (ϖ' a)

end AbcNumberFields.ThetaHeights.Section
