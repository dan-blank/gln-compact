import ArtinConjecture.SolubleLayers.TwistPolynomials.ArtinFormalism
import ArtinConjecture.SolubleLayers.TwistPolynomials.Dominance.Torus
noncomputable section
namespace ArtinSoluble.G.Real
open R Charts Char Ctx
variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {C : Ctx D} {L L' : LimitField p} {ι ι' : Type} {χ χ' ψ : C.UnitValuedFunctions}
  {w : ι → Place p} {c : ι → ι} {v : Place p} {S Z : Set (Place p)} {k : ℕ} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
open Iwasawa IsLocalRing
open MvPolynomial (aeval)
open CharacterDominance (Triv IsSmallEvaluation)
variable {T : Type} [CommGroup T] [TopologicalSpace T] [IsFiniteZpModule p T] [IsMulTorsionFree T] {γ : 𝔾 p → T}

variable (D L w S γ) in
structure Fam : Prop where
  mul : CharacterDominance.Mul L γ
  cont : ContinuousOn γ L
  unr : ∀ v ∉ S, Triv L γ v.I
  triv : ∀ i, Triv L γ (w i).D

end ArtinSoluble.G.Real
