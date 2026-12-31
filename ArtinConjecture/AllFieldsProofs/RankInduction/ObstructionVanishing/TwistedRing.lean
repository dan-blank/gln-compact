import ArtinConjecture.AllFields.EveryField.RankInduction.Representability
import ArtinConjecture.AllFields.EveryField.RankInduction.Levels
import ArtinConjecture.AllFields.Selmer.Statements
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.BasePointObstruction
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA Filter IsLocalRing

section Tw
variable {C : Type} [CommRing C]

def sqz (N : Ideal C) : Subalgebra C (DualNumber C) where
  carrier := {x | x.snd ∈ N}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, TrivSqZeroExt.snd_mul, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at *
    exact N.add_mem (N.mul_mem_left _ hb) (N.mul_mem_right _ ha)
  add_mem' {a b} ha hb := by simp only [Set.mem_ofPred_eq, TrivSqZeroExt.snd_add] at *; exact N.add_mem ha hb
  algebraMap_mem' c := by simp [TrivSqZeroExt.algebraMap_eq_inl]

def twist (N : Ideal C) (l : C) : Ideal (sqz N) :=
  Ideal.span {x | ∃ m ∈ N, (x : DualNumber C) = TrivSqZeroExt.inl m - TrivSqZeroExt.inr (l * m)}

abbrev TwistedSquareZeroRing (N : Ideal C) (l : C) : Type := sqz N ⧸ twist N l

def ιT (N : Ideal C) (l : C) : C →+* TwistedSquareZeroRing N l :=
  (Ideal.Quotient.mk (twist N l)).comp ((TrivSqZeroExt.inlAlgHom C C C).codRestrict (sqz N) fun c =>
    show (TrivSqZeroExt.inl c : DualNumber C).snd ∈ N by simp).toRingHom

def twKer (N : Ideal C) (l : C) : Ideal (TwistedSquareZeroRing N l) :=
  (RingHom.ker ((Ideal.Quotient.mk N).comp ((TrivSqZeroExt.fstHom C C C).toRingHom.comp (sqz N).val.toRingHom))).map
    (Ideal.Quotient.mk (twist N l))

instance instAlgebraTw (N : Ideal C) (l : C) {O : Type} [CommRing O] [Algebra O C] : Algebra O (TwistedSquareZeroRing N l) :=
  ((ιT N l).comp (algebraMap O C)).toAlgebra
end Tw

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {𝔶 : Ideal (𝒰 O D.K n)}

end ArtinAllFieldsProofs.BasePointObstruction
