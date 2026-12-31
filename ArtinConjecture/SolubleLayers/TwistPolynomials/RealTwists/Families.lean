import ArtinConjecture.SolubleLayers.TwistPolynomials.Descent.Lemmas
noncomputable section
namespace ArtinSoluble.G.Real
open R Charts Char Ctx
set_option linter.unusedSectionVars false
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

namespace Fam
variable (h : Fam L w S γ)
include h

theorem prod {T' : Type} [CommGroup T'] [TopologicalSpace T'] {γ' : 𝔾 p → T'} (h' : Fam L w Z γ') : Fam L w (S ∪ Z) fun g => (γ g, γ' g) :=
  ⟨fun g a x b => Prod.ext (h.1 g a x b) (h'.1 g a x b), h.2.prodMk h'.2,
    fun v n g a b => Prod.ext (h.3 v (n ∘ .inl) g a b) (h'.3 v (n ∘ .inr) g a b), fun i g a b => Prod.ext (h.4 i g a b) (h'.4 i g a b)⟩

end Fam
end ArtinSoluble.G.Real
