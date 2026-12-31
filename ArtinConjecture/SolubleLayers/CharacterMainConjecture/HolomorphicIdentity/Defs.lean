import ArtinConjecture.SolubleLayers.CharacterMainConjecture.SpreadingOut.Chart
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Statement
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.Statement
import ArtinConjecture.SolubleLayers.ZetaCocycles.FlippedFunctions
noncomputable section
namespace ArtinSoluble.C.Mix.HolomorphicIdentity
open Filter Lines
open PadicHodge (Qp Γ epsL)
open scoped SpreadingBranches

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T : Set (Place p)} {F : Z.Flip B} {τ : GQ}

structure Nice (N T : Set (Place p)) (X : Set (Z.Twist K)) (y : Z.Twist K → 𝕌 p) : Prop where
  hol : ∀ χ ∈ X, ∀ (σ : Type) [Fintype σ] (γ : Z.Coords K σ), Z.UnrOut T γ →
    P.HolOn {ξ : P.Chars p σ | χ * ξ.comp γ ∈ X} fun ξ => y (χ * ξ.comp γ)
  bdd : ∀ χ ∈ X, ∀ (σ : Type) [Fintype σ] (γ : Z.Coords K σ), Z.UnrOut (T \ N) γ →
    ∃ a, P.Bdd a ∧ ∀ ξ : P.Chars p σ, y (χ * ξ.comp γ) = P.ev a ξ

variable (B T) in
def IsAlgPt (χ : Z.Twist K) (k : GQ → ℤ) : Prop := ∃ S χ', IsAlgSeq B T χ k S χ'

variable (F τ) in
def both : Set GQ := F.embeddingsOver₂ τ ∪ F.embeddingsOver₂ (Qb.conj * τ)

variable (fr : Frame t K) (S T) (χ : Z.Twist K)

end ArtinSoluble.C.Mix.HolomorphicIdentity
