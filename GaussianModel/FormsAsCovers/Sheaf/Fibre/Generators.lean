import GaussianModel.FormsAsCovers.Sheaf.Fibre.ScalarSpan

noncomputable section

namespace FormsAsCovers.Sheaf.Fibre

open CategoryTheory Limits RamanujanBound
open NullSerreQuotient (Q)

variable {K K' C S : Type*} [Category K] [Category K'] [Category C] (J : K ⥤ C) {X X' : C} {E : K' ⥤ C} {ε : ℝ}

structure Gen (X : C) where
  U : C
  A : K
  u : U ⟶ X
  ρ : U ⟶ J.obj A

variable {J}

def Gen.Maps (a : Gen J X) (b : Gen J X') (s : X ⟶ X') : Prop := ∃ w v, w ≫ b.u = a.u ≫ s ∧ w ≫ b.ρ = a.ρ ≫ J.map v

variable [Abelian C] [SemiLength C]

variable (act : S → (E ⟶ E)) (y : S) (is : ∀ A, Gen J (E.obj A) → Prop)

variable [Abelian K'] [SemiLength K']

variable {act y is} [E.Additive]

variable (E) in
structure Descends (E' : NullSerreQuotient K' ⥤ NullSerreQuotient C) where
  iso (X : K') : (Q C).obj (E.obj X) ≅ E'.obj ((Q K').obj X)
  natural {X Y : K'} (f : X ⟶ Y) : (iso X).hom ≫ E'.map ((Q K').map f) = (Q C).map (E.map f) ≫ (iso Y).hom

variable [Abelian K] [SemiLength K] {E' : NullSerreQuotient K' ⥤ NullSerreQuotient C} {J' : NullSerreQuotient K ⥤ NullSerreQuotient C} (α : Descends E E') (β : Descends J J')

abbrev Gen.down {X A} (a : Gen J (E.obj X)) (e : (Q K').obj X ≅ A) : Gen J' (E'.obj A) :=
  ⟨_, _, (Q C).map a.u ≫ (α.iso X).hom ≫ E'.map e.hom, (Q C).map a.ρ ≫ (β.iso a.A).hom⟩

variable (is) in
def Down (A) (a : Gen J' (E'.obj A)) : Prop := ∃ X b e, is X b ∧ b.down α β e = a

end FormsAsCovers.Sheaf.Fibre
