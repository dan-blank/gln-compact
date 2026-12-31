import AbelianVarieties.ThetaFunctions.EmbeddedTorus.TorsionAction
import AbelianVarieties.ThetaFunctions.Polarisation.Defs
import AbelianVarieties.ThetaFunctions.Exponential.EtaleChart

namespace ConjugateThetaModels.J

open Matrix Five TorusPolarisation TorusPolarisation.T ThetaAlgebraization AnalyticThetaSeries.K Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ} {M : Fld}
  {e : Qb →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (V (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × V (Fin g))}

structure IsConjugateTorusGraph (Ω : Matrix (Fin g) (Fin g) ℂ) (σ : RingAut ℂ) (Λ : AddSubgroup (Fin g → ℂ))
    (K : AddSubgroup (V (Fin g))) (G : AddSubgroup ((Fin g → ℂ) × V (Fin g))) : Prop where
  sg : InSiegelHalfSpace₂ Ω
  lat : Lat Λ
  le : K ≤ StandardLattice₂ g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ StandardLattice₂ g, m • l ∈ K
  left : ∀ z, ∃ a, (z, a) ∈ G
  right : ∀ a, ∃ z, (z, a) ∈ G
  fst : ∀ z, (z, 0) ∈ G ↔ z ∈ Λ
  snd : ∀ a, (0, a) ∈ G ↔ a ∈ K
  hol : ∀ x, ∃ q : (Fin g → ℂ) → ThetaIndex (Fin g) 4 → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧
    ∀ a, (z, a) ∈ G → ∃ c : ℂ, (fun b => σ (vec 4 Ω a b)) = c • q z

def ConjugateThetaHolomorphic (Ω : Matrix (Fin g) (Fin g) ℂ) (j : V (Fin g) →+ A) (σ : RingAut ℂ) (φ : A → A) : Prop :=
  ∀ x, ∃ q : (Fin g → ℂ) → ThetaIndex (Fin g) 4 → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧
    ∀ a a', φ (j a) = j a' → per Ω a' = z → ∃ c : ℂ, (fun b => σ (vec 4 Ω a b)) = c • q z

structure TorusGaloisAction (Ω : Matrix (Fin g) (Fin g) ℂ) (j : V (Fin g) →+ A)
    (φ : Five.Fix (e '' M) →* Module.End ℤ A) : Prop where
  sg : InSiegelHalfSpace₂ Ω
  ker : j.ker ≤ StandardLattice₂ g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ StandardLattice₂ g, j (m • l) = 0
  mem : ∀ σ a, φ σ (j a) ∈ j.range
  tor : ∀ (n : ℕ) y, n ≠ 0 → n • y = 0 → ∃ S : Finset Qb, ∀ σ : Five.Fix (e '' M),
    (∀ z ∈ S, σ.1 (e z) = e z) → φ σ y = y
  hol : ∀ σ, ConjugateThetaHolomorphic Ω j σ.1 (φ σ)

end ConjugateThetaModels.J
