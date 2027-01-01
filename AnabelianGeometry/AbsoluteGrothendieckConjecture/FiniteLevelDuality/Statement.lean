import AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statement

namespace AbsoluteGrothendieck.DualityKoszulLatticeNorm
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section PD
variable {Φ : Type} [Group Φ]

abbrev QuotientGroupAlgebra (U : Subgroup Φ) [U.Normal] := MonoidAlgebra (ZMod p) (Φ ⧸ U)

def bar (U : Subgroup Φ) [U.Normal] (g : Φ) : QuotientGroupAlgebra p U := MonoidAlgebra.single (g : Φ ⧸ U) 1

def aug (U : Subgroup Φ) [U.Normal] : QuotientGroupAlgebra p U →ₐ[ZMod p] ZMod p := MonoidAlgebra.lift _ _ _ 1

variable [TopologicalSpace Φ]

def Crossed (U : Subgroup Φ) [U.Normal] (c : Φ → QuotientGroupAlgebra p U) : Prop :=
  IsLocallyConstant c ∧ ∀ g h, c (g * h) = c g + bar p U g * c h

def HasPoincareDualityClassAtLevel (R : Subgroup Φ) (β₀ : Φ → ZMod p) (U : Subgroup Φ) [U.Normal] : Prop :=
  ∃ β : Φ → QuotientGroupAlgebra p U, (∀ r ∈ R, ∀ r' ∈ R, β (r * r') = β r + β r') ∧
    (∀ g, ∀ r ∈ R, β (g * r * g⁻¹) = bar p U g * β r) ∧ (∀ r ∈ R, aug p U (β r) = β₀ r) ∧
    ∀ g, ∃ c, Crossed p U c ∧ ∀ r ∈ R, c r = β r * (bar p U g - 1)

end PD

abbrev KoszulGroupRing (t k : ℕ) := AddMonoidAlgebra 𝓞_ℂ_[p] (Fin t → ZMod (p ^ k))

def KoszulGenerator (t k : ℕ) (i : Fin t) : KoszulGroupRing p t k := AddMonoidAlgebra.single (Pi.single i 1) 1 - 1

def KoszulNormElement (t k : ℕ) (i : Fin t) : KoszulGroupRing p t k :=
  ∑ j : ZMod (p ^ k), AddMonoidAlgebra.single (Pi.single i j) 1

def KoszulAugmentation (t k : ℕ) : KoszulGroupRing p t k →ₐ[𝓞_ℂ_[p]] 𝓞_ℂ_[p] := AddMonoidAlgebra.lift _ _ _ 1

def KoszulDivisibility : Prop :=
  ∀ (t k σ : ℕ) (C : Matrix (Fin t) (Fin t) (KoszulGroupRing p t k)) (γ : 𝓞_ℂ_[p]) (g : KoszulGroupRing p t k),
    γ ≠ 0 → σ < t →
    (∀ j, ∑ i, KoszulGenerator p t k i * C i j = γ • g * KoszulGenerator p t k j) →
    (∀ ψ : KoszulGroupRing p t k →ₐ[𝓞_ℂ_[p]] ℂ_[p], (C.map ψ).rank ≤ σ) →
      ((p : 𝓞_ℂ_[p]) ^ (k * t)) ∣ γ ^ σ * KoszulAugmentation p t k g ^ (σ + 1) * (p : 𝓞_ℂ_[p]) ^ (k * σ)

end
end AbsoluteGrothendieck.DualityKoszulLatticeNorm
