import GaussianModel.FormsAsCovers.Sheaf.Fibre.InvariantBand
import GaussianModel.FormsAsCovers.Sheaf.Fibre.FibreCokernel

noncomputable section

namespace FormsAsCovers.Sheaf.Fibre

open CategoryTheory Limits RamanujanBound
open Formula (lift liftIso)

variable {P C : Type*} [Category P] [Preadditive P] [Category C] [Abelian C] (L : Line P) (W : P ⥤ C) {θ ε : ℝ}

@[simps] def Line.nat (f : L.S) : W ⟶ L.τ ⋙ W := ⟨fun V => W.map (L.sec V f), fun _ _ k => by simpa using W.congr_map (L.natural k f)⟩

structure Pole where
  O : P ⥤ C
  [additive : O.Additive]
  p : L.τ ⋙ W ⟶ O
  zero : L.nat W L.x ≫ p = 0
  epi (V) : Epi (p.app V)
  desc {V Z} (u : _ ⟶ Z) : (L.nat W L.x).app V ≫ u = 0 → ∃ v, p.app V ≫ v = u
  koszul (V) : Epi ((L.nat W L.y ≫ p).app (L.τ.obj V))

attribute [instance] Pole.additive Pole.epi Pole.koszul

variable {L W} [W.Additive] [HasFiniteBiproducts P] (O : Pole L W) {A A' : Formula P}

namespace Pole

abbrev ρ (A : Formula P) := (liftNat (L.nat W L.y ≫ O.p)).app A

structure Clean (A : Formula P) : Prop where
  gen : ∃ (V : P) (q : (Formula.of P).obj V ⟶ A), Epi q
  epi : Epi (O.ρ A)
  desc {Z} (u : _ ⟶ Z) : (liftNat (L.nat W L.x)).app A ≫ u = 0 → ∃ v, (liftNat O.p).app A ≫ v = u

variable {O}

theorem Clean.exists_desc (h : O.Clean A) (i : A ⟶ A') {Z} {u : _ ⟶ Z} (z : (liftNat (L.nat W L.x)).app A' ≫ u = 0) :
    ∃ v, (liftNat O.p).app A ≫ v = (lift (L.τ ⋙ W)).map i ≫ u := h.desc _ (by rw [← NatTrans.naturality_assoc, z, comp_zero])

theorem Clean.sum (h : O.Clean A) (k : O.Clean A') : O.Clean (A ⊞ A') where
  gen := by
    obtain ⟨⟨U, p, _⟩, V, q, _⟩ := And.intro h.gen k.gen
    have := hasBinaryBiproducts_of_finite_biproducts P; have := preservesBinaryBiproducts_of_preservesBiproducts (Formula.of P)
    exact ⟨_, ((Formula.of P).mapBiprod U V).hom ≫ biprod.map p q, epi_comp ..⟩
  epi := Preadditive.epi_of_cancel_zero _ fun u z => by
    have n {X} (i : X ⟶ A ⊞ A') (_ : Epi (O.ρ X)) : (lift O.O).map i ≫ u = 0 := zero_of_epi_comp (O.ρ X) (by rw [← NatTrans.naturality_assoc, z, comp_zero])
    rw [← Category.id_comp u, ← (lift O.O).map_id, ← biprod.total]
    simp [-biprod.total, n _ h.epi, n _ k.epi]
  desc u z := by
    obtain ⟨⟨a, p⟩, b, q⟩ := And.intro (h.exists_desc biprod.inl z) (k.exists_desc biprod.inr z)
    refine ⟨(lift O.O).map biprod.fst ≫ a + (lift O.O).map biprod.snd ≫ b, ?_⟩
    rw [Preadditive.comp_add, ← NatTrans.naturality_assoc, ← NatTrans.naturality_assoc, p, q, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
      ← Preadditive.add_comp, ← Functor.map_add, biprod.total]; simp

end Pole

structure Frame {G : C} (b : L.S → (G ⟶ G)) where
  A : Formula P
  clean : O.Clean A
  u : (lift W).obj A ⟶ G
  v : (lift (L.τ ⋙ W)).obj A ⟶ G
  comm (f) : (liftNat (L.nat W f)).app A ≫ v = u ≫ b f

namespace Frame

variable {O} {G G' : C} {b : L.S → (G ⟶ G)} {b' : L.S → (G' ⟶ G')} (F F' : Frame O b)

abbrev push (s : G ⟶ G') (h : ∀ f, s ≫ b' f = b f ≫ s) : Frame O b' := ⟨F.A, F.clean, F.u ≫ s, F.v ≫ s, fun f => by rw [reassoc_of% F.comm, Category.assoc, h]⟩

abbrev sum : Frame O b := ⟨_, F.clean.sum F'.clean, (lift W).map biprod.fst ≫ F.u + (lift W).map biprod.snd ≫ F'.u,
  (lift (L.τ ⋙ W)).map biprod.fst ≫ F.v + (lift (L.τ ⋙ W)).map biprod.snd ≫ F'.v, fun f => by
    rw [Preadditive.comp_add, ← NatTrans.naturality_assoc, ← NatTrans.naturality_assoc, F.comm, F'.comm]; simp⟩

end Frame

end FormsAsCovers.Sheaf.Fibre
