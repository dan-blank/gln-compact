import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.Defs
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Reciprocity.Main
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Exponential
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.DualExponential
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.Statement
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LocalDuality.Family
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LocalDuality.CauchyBinet

namespace ArtinSoluble.C.Zeta.Flip.Leg
open PadicHodge Rec
variable {p : ℕ} [Fact p.Prime] (L : Leg p) (z : P.Roots p) {κ : Type} [Fintype κ] [DecidableEq κ] (s : κ → Γ p)

def IsLinear (ψ : Rec.Char p L.𝒢 → Rec.Char p L.𝒢) (ok : Rec.Char p L.𝒢 → (Emb p L.K → ℤ) → Prop)
    (c : Rec.Char p L.𝒢 → (Emb p L.K → ℤ) → ℂ_[p]) : Prop :=
  ∀ a b : L.𝒢, ∃ (N n : ℕ) (h : Fin n → κ → Γ p → Iwasawa ℤ_[p] L.𝒢) (α : Fin n → Rec.Char p L.𝒢 → M p (Fin L.m)),
    (∀ l i, L.IsCoc (h l i)) ∧ (∀ l, IsFam (CompletedUnramifiedIntegers p L.K) (α l)) ∧
    ∀ (χ : Rec.Char p L.𝒢) (μ : Γ p → (Qp p)ˣ) (f : Iwasawa ℤ_[p] L.𝒢 →ₐ[ℤ_[p]] Qp p) k, (∀ g : L.K.fixingSubgroup, μ g = χ (L.A.gal g)) →
      (∀ g, f (Iwasawa.of _ g) = χ g) → χ a ≠ 1 → χ b ≠ L.A.eps b → L.Crit (ψ χ) k → ok χ k →
      ∑ l, (Matrix.of fun i j => expStar z μ (s i) (f ∘ h l j)).det • α l (ψ χ) -
        (((χ.toC a - 1) * (χ.toC b - L.A.eps.toC b)) ^ N * c χ k) • L.vec z (ψ χ) k 0 ∈ L.G.cob L.U ((ψ χ).on L.A.art L.U.π)

end ArtinSoluble.C.Zeta.Flip.Leg
