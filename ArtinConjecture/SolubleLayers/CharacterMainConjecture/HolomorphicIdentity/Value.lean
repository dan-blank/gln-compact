import ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.LocalMultivector
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.CriticalTwists.Level
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.CriticalTwists.Series
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.CriticalTwists.Coefficients
noncomputable section
namespace ArtinSoluble.C.Mix.HolomorphicIdentity.IwasawaFunctions₂
open Filter Lines
open PadicHodge (Qp Γ epsL)
open scoped SpreadingBranches

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T : Set (Place p)} {F : Z.Flip B} {τ : GQ}
  {χ ψ : Z.Twist K} {O R : Type} [CommRing O] [CommRing R] {fr : Frame (.flip F τ) K} {i : Fin fr.n} {z : P.Roots p} (G : Germ T F τ ψ O) {Δ : fr.Form T ℤ_[p]}
open Loc Matrix
open System (zpFinite)
open Wt0 (hm exists_root_of_hm_eq_zero)
local notation "ιC" => algebraMap ℂ_[p] (𝕌 p)

end ArtinSoluble.C.Mix.HolomorphicIdentity.IwasawaFunctions₂
