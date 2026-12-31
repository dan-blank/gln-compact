import ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.LocalMultivector
noncomputable section
namespace ArtinSoluble.C.Mix.HolomorphicIdentity.IwasawaFunctions₂
open Filter Lines
open PadicHodge (Qp Γ epsL)
open scoped SpreadingBranches

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T : Set (Place p)} {F : Z.Flip B} {τ : GQ}
  {χ ψ : Z.Twist K} {O : Type} [CommRing O] {fr : Frame (.flip F τ) K} {i : Fin fr.n} {z : P.Roots p} (G : Germ T F τ ψ O) (D : Pres T fr i)
open Loc Matrix
local notation "ιC" => algebraMap ℂ_[p] (𝕌 p)

end ArtinSoluble.C.Mix.HolomorphicIdentity.IwasawaFunctions₂
