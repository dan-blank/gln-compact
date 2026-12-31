import ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.Defs
import ForMathlib.Compatibility.MemLp
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.Shapiro.HodgeCorestriction
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.Shapiro.Embeddings
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Places
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Exponential
noncomputable section
namespace ArtinSoluble.C.Mix.HolomorphicIdentity.Shapiro₂
open Lines P.Fn
open PadicHodge (Qp Γ epsL)
variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {K L : LimitField p} {S : Set (Place p)} {F : Z.Flip B} {τ : GQ} {b : Bool} {x l : 𝔾 p}
  {ν : Type} [Fintype ν] [DecidableEq ν] {V : MatRep L.toSubgroup ν (Qp p)} {ψ : Z.Twist K}

variable (V) in
def act (g : 𝔾 p) : Module.End (Qp p) (ν → Qp p) := (V (inK _ g)).mulVecLin

variable {π : (ν → Qp p) →ₗ[Qp p] Qp p} {v : ν → Qp p} {t : ν → 𝔾 p} (I : Ind L.toSubgroup K.toSubgroup (act V) (fun g => ψ (inK _ g)) π v t)
  (fixed : IsFixedField K.toSubgroup)
include I fixed

end ArtinSoluble.C.Mix.HolomorphicIdentity.Shapiro₂
