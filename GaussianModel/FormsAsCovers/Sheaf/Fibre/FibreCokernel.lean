import GaussianModel.FormsAsCovers.Sheaf.RationalSheaves

noncomputable section

namespace FormsAsCovers.Sheaf

open CategoryTheory Limits RamanujanBound
open Formula (lift)

variable {P C : Type*} [Category P] [Preadditive P] [Category C] [Abelian C]

variable (P C) in
structure Point where
  (W₀ W₁ W₂ O : P ⥤ C)
  [additive₀ : W₀.Additive]
  [additive₁ : W₁.Additive]
  [additive₂ : W₂.Additive]
  [additive : O.Additive]
  (x₀ y₀ : W₀ ⟶ W₁)
  (x₁ y₁ : W₁ ⟶ W₂)
  p : W₂ ⟶ O
  comm : x₀ ≫ y₁ = y₀ ≫ x₁
  zero : x₁ ≫ p = 0
  epi (V) : Epi (p.app V)
  desc {V Z} (u : W₂.obj V ⟶ Z) : x₁.app V ≫ u = 0 → ∃ v, p.app V ≫ v = u

attribute [instance] Point.additive₀ Point.additive₁ Point.additive₂ Point.additive Point.epi

variable [HasFiniteBiproducts P] {A B F F' : Formula P} {ε : ℝ}

theorem epi_liftNat_of {W W' : P ⥤ C} [W.Additive] [W'.Additive] (u : W ⟶ W') (V : P) [Epi (u.app V)] : Epi ((liftNat u).app ((Formula.of P).obj V)) := by
  rw [liftNat_of]; infer_instance

namespace Point

variable (L : Point P C)

abbrev fib (F : Formula P) : C := cokernel ((liftNat L.x₁).app F)

abbrev fibMap (f : F ⟶ F') : L.fib F ⟶ L.fib F' := cokernel.map _ _ ((lift L.W₁).map f) ((lift L.W₂).map f) ((liftNat L.x₁).naturality f).symm

structure IsChart (a : A ⟶ F) : Prop where
  epi : Epi ((liftNat (L.y₁ ≫ L.p)).app A)
  ex : ∃ φ : _ ⟶ L.fib F, (liftNat L.p).app A ≫ φ = (lift L.W₂).map a ≫ cokernel.π _

variable {L} {a : A ⟶ F} {b : B ⟶ F}

namespace IsChart

def φ (h : L.IsChart a) : (lift L.O).obj A ⟶ L.fib F := h.ex.choose

@[reassoc (attr := simp)] theorem w (h : L.IsChart a) : (liftNat L.p).app A ≫ h.φ = (lift L.W₂).map a ≫ cokernel.π _ := h.ex.choose_spec

theorem comp (h : L.IsChart a) (f : F ⟶ F') : L.IsChart (a ≫ f) := ⟨h.epi, h.φ ≫ L.fibMap f, by simp⟩

theorem of {V : P} (e : Epi ((L.y₁ ≫ L.p).app V)) (q : (Formula.of P).obj V ⟶ F) : L.IsChart q := by
  have z : (liftNat L.x₁).app _ ≫ (lift L.W₂).map q ≫ cokernel.π ((liftNat L.x₁).app F) = 0 := by rw [← NatTrans.naturality_assoc]; simp [-NatTrans.naturality_assoc]
  obtain ⟨v, h⟩ := L.desc ((Formula.liftIso L.W₂).inv.app V ≫ (lift L.W₂).map q ≫ cokernel.π ((liftNat L.x₁).app F))
    (zero_of_epi_comp ((Formula.liftIso L.W₁).hom.app V) (by simpa only [liftNat_of, Category.assoc] using z))
  exact ⟨epi_liftNat_of .., (Formula.liftIso L.O).hom.app V ≫ v, by simp [liftNat_of, h]⟩

end IsChart

variable [SemiLength C] (L)

variable {L}

end Point

end FormsAsCovers.Sheaf
