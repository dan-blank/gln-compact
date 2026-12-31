import ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.IwasawaFunctions
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Periods.UnramifiedPeriods
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.TwistLogarithm
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.CriticalTwists.AlgebraicSequences
import ArtinConjecture.SolubleLayers.ZetaCocycles.Twists
import ArtinConjecture.SolubleLayers.LinearMethod.Families.Hypotheses.CuspForms
import ArtinConjecture.SolubleLayers.PadicPeriods.ExponentialFunctoriality
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.Shapiro.Embeddings
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.GaloisFormGerms
noncomputable section
namespace ArtinSoluble.C.Mix.HolomorphicIdentity.IwasawaFunctions₂
open Filter Lines
open PadicHodge (Qp Γ epsL)
open scoped SpreadingBranches

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T : Set (Place p)} {F : Z.Flip B} {τ : GQ}
  {χ ψ : Z.Twist K} {σ O : Type} [Fintype σ] [CommRing O] {fr : Frame (.flip F τ) K} {i : Fin fr.n} {z : P.Roots p}
open Loc Matrix
scoped instance : DecidableEq (𝔾 p) := fun _ _ => Classical.propDecidable _
local notation "ιC" => algebraMap ℂ_[p] (𝕌 p)

variable (T F τ ψ O) in
structure Germ where
  level : IsLevel K T
  fixed : IsFixedField K.toSubgroup
  self : ψ ∈ hyper T F τ ψ
  val : hyper T F τ ψ → O →+* 𝕌 p
  x : O →+* Qp p
  j : Iwasawa ℤ_[p] (Cl K.toSubgroup T) →+* O
  hx : ∀ a, emb (x a) = val ⟨ψ, self⟩ a
  hj : ∀ χ a, val χ (j a) = emb (evalAlgebraic T χ.1 a)
  zero : ∀ a, (∀ χ, val χ a = 0) → a = 0
  lift : ∀ y ∈ nice T F.mix (hyper T F τ ψ), ∀ q, y ψ = emb q → ∃ a, x a = q ∧ ∀ χ, val χ a = y χ
  isNice : ∀ a, ∃ y : nice T F.mix (hyper T F τ ψ), ∀ χ : hyper T F τ ψ, atPt χ.1 y = val χ a

variable (G : Germ T F τ ψ O) (D : Pres T fr i)

variable (mix : fr.place i ∈ F.mix) (ht : (Typ.flip F τ).Good) (hK : (Typ.flip F τ).Over K)
include mix

end ArtinSoluble.C.Mix.HolomorphicIdentity.IwasawaFunctions₂
