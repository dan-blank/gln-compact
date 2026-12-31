import ArtinConjecture.SolubleLayers.CharacterMainConjecture.StatementOrdinary
import ArtinConjecture.SolubleLayers.ZetaCocycles.StatementFlipped
import ArtinConjecture.SolubleLayers.SelmerGroups.Lines.Defs
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisFormsDefs

noncomputable section
namespace ArtinSoluble.C
open Z Filter Topology Lines

variable {p : ℕ} [Fact p.Prime] {B : Base p} {L : LimitField p} {ν : Type} [Fintype ν] [DecidableEq ν]

variable (F : Flip B) (τ : GQ) (V : MatRep L.toSubgroup ν (PadicAlgCl p)) (S : Set (Place p))

structure BigChar (M : LimitField p) (S : Set (Place p)) where
  A : Type
  [ring : CommRing A]
  [cnl : CA.IsCNL A]
  [alg : Algebra ℤ_[p] A]
  ρ : MatRep M.toSubgroup Unit A
  rep : ρ.IsRep A S

attribute [instance] BigChar.ring BigChar.cnl BigChar.alg

end ArtinSoluble.C
