import ArtinConjecture.AllFields.GammaSpaces.CyclicTower.DirectSystemDefs
import ArtinConjecture.AllFields.GammaSpaces.FiniteProjectiveDimension.Cones
import ArtinConjecture.AllFields.GammaSpaces.StableHomology.Properties
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Lim

variable (p : ℕ) {κ : Type} [Field κ] {I I' J : Type} [SmallCategory I] [SmallCategory I'] [SmallCategory J]
  {𝓘 𝓙 : Type*} [Category* 𝓘] [Category* 𝓙]

def IsTateEquivalence {X Y : J ⥤ GSp} (f : X ⟶ Y) : Prop := ConeFiniteProjDim ((each J (ch (ZMod p))).map f)

structure IsHomologyShift (N : ℕ) (X Y : 𝓘 ⥤ GSp) : Prop where
  low : ∀ i < N, ∀ x, IsZero ((H (ZMod p) i).obj (Y.obj x))
  iso (R : Type) [CommRing R] : IsNilpotent (p : R) → ∀ i j, i + N = j → Nonempty (X ⋙ H R i ≅ Y ⋙ H R j)

variable {p}

lemma tateEqv_def (u : J ⥤ I) {X Y : KSp κ I} (f : X ⟶ Y) :
    TateEqv p u f ↔ IsTateEquivalence p (Functor.whiskerLeft (u ⋙ Prod.sectL I (SingleObj.star κˣ)) f) := Iff.rfl

lemma isEqv_iff_isIso {R : Type} [CommRing R] {X Y : GSp} {f : X ⟶ Y} : IsEqv R f ↔ ∀ i, IsIso ((H R i).map f) :=
  (quasiIso_iff _).trans (forall_congr' fun i => quasiIsoAt_iff_isIso_homologyMap ((ch R).map f) i)

section
variable {X Y Z X' Y' : J ⥤ GSp} {f : X ⟶ Y} {g : Y ⟶ Z}

lemma IsTateEquivalence.of_weakEquiv (h : ∀ j, IsEqv (ZMod p) (f.app j)) : IsTateEquivalence p f := finPd_of_quasiIso h
lemma IsTateEquivalence.of_isIso (f : X ⟶ Y) [IsIso f] : IsTateEquivalence p f := .of_weakEquiv fun _ => isEqv_iff_isIso.2 fun _ => inferInstance
lemma IsTateEquivalence.comp_iff_right (h : IsTateEquivalence p f) : IsTateEquivalence p (f ≫ g) ↔ IsTateEquivalence p g := by
  unfold IsTateEquivalence; rw [Functor.map_comp]; exact ConeFiniteProjDim.comp_iff_right h
end

attribute [local irreducible] H IsTateEquivalence IsEqv

namespace IsHomologyShift
variable {N M : ℕ} {X Y Z : 𝓘 ⥤ GSp}

lemma trans (h : IsHomologyShift p N X Y) (h' : IsHomologyShift p M Y Z) : IsHomologyShift p (N + M) X Z where
  low i hi x := by
    by_cases c : i < M
    · exact h'.low i c x
    · obtain ⟨e⟩ := h'.iso (ZMod p) (by simp) (i - M) i (by omega)
      exact (h.low (i - M) (by omega) x).of_iso (e.app x).symm
  iso R _ hR i j e := ⟨(h.iso R hR i _ rfl).some ≪≫ (h'.iso R hR _ j (by omega)).some⟩

lemma res (h : IsHomologyShift p N X Y) (u : 𝓙 ⥤ 𝓘) : IsHomologyShift p N (u ⋙ X) (u ⋙ Y) :=
  ⟨fun i hi _ => h.low i hi _, fun R _ hR i j e => ⟨Functor.isoWhiskerLeft u (h.iso R hR i j e).some⟩⟩

lemma symm (h : IsHomologyShift p 0 X Y) : IsHomologyShift p 0 Y X := ⟨nofun, fun R _ hR i j e => ⟨(h.iso R hR j i e.symm).some.symm⟩⟩

lemma of_iso (e : X ≅ Y) : IsHomologyShift p 0 X Y := ⟨nofun, by rintro R _ _ i _ rfl; exact ⟨Functor.isoWhiskerRight e _⟩⟩

lemma of_eqv [Fact p.Prime] (f : X ⟶ Y) (h : ∀ x, IsEqv (ZMod p) (f.app x)) : IsHomologyShift p 0 X Y := by
  refine ⟨nofun, ?_⟩
  rintro R _ hR i _ rfl
  have : IsIso (Functor.whiskerRight f (H R i)) :=
    (NatTrans.isIso_iff_isIso_app _).2 fun x => isEqv_iff_isIso.1 ((h x).of_nilpotent R hR) i
  exact ⟨asIso (Functor.whiskerRight f (H R i))⟩

lemma isZero_iff (h : IsHomologyShift p N X Y) (i j : ℕ) (e : i + N = j) (x : 𝓘) :
    IsZero ((H (ZMod p) i).obj (X.obj x)) ↔ IsZero ((H (ZMod p) j).obj (Y.obj x)) :=
  ((h.iso (ZMod p) (by simp) i j e).some.app x).isZero_iff

lemma add_of_iso {R : Type} [CommRing R] {F G : 𝓘 ⥤ ModuleCat.{0} R} (e : F ≅ G) {x : 𝓘} (a b c : x ⟶ x)
    (h : F.map a + F.map b = F.map c) : G.map a + G.map b = G.map c := by
  rw [← cancel_epi (e.hom.app x), Preadditive.comp_add]
  simp only [← e.hom.naturality, ← h, Preadditive.add_comp]

lemma isMod_iff {X Y : KSp κ I} (h : IsHomologyShift p N X Y) : IsMod p X ↔ IsMod p Y := by
  refine ⟨fun ⟨A, d, hd⟩ => ⟨fun i n a b c e => ?_, d + N, fun n hn x => ?_⟩,
    fun ⟨A, d, hd⟩ => ⟨fun i n a b c e => ?_, d, fun n hn x => ?_⟩⟩
  · by_cases l : n < N
    · exact (h.low n l _).eq_of_src _ _
    · exact add_of_iso (h.iso (ZMod p) (by simp) (n - N) n (by omega)).some (x := (i, .star _)) (𝟙 i, a) (𝟙 i, b) (𝟙 i, c) (A i _ a b c e)
  · exact (h.isZero_iff (n - N) n (by omega) x).1 (hd _ (by omega) x)
  · exact add_of_iso (h.iso (ZMod p) (by simp) n _ rfl).some.symm (x := (i, .star _)) (𝟙 i, a) (𝟙 i, b) (𝟙 i, c) (A i _ a b c e)
  · exact (h.isZero_iff n _ rfl x).2 (hd _ (by omega) x)
end IsHomologyShift

lemma scal_restriction_obj (u : J ⥤ I) (X : KSp κ I) (j : J) (a : κˣ) : scal ((scalarDiagramRestriction κ u).obj X) j a = scal X (u.obj j) a :=
  congrArg (fun f => X.map (X := (u.obj j, .star _)) (Y := (u.obj j, .star _)) (f, a)) (u.map_id j)

lemma isMod_restriction (u : J ⥤ I) {X : KSp κ I} (h : IsMod p X) : IsMod p ((scalarDiagramRestriction κ u).obj X) :=
  ⟨fun j n a b c e => by simp only [scal_restriction_obj]; exact h.add _ n a b c e, h.bounded.imp fun _ hd n hn _ => hd n hn _⟩

section
variable {α β : Type} {u : α → J ⥤ I} {v : β → J ⥤ I'} {X Y Z : KSp κ I}

lemma link (hX : IsMod p X) (hY : IsMod p Y) (f : X ⟶ Y) (h : ∀ a, TateEqv p (u a) f) : Linked p u X Y := .rel _ _ ⟨hX, hY, f, h⟩
lemma link_symm (h : Linked p u X Y) : Linked p u Y X := Relation.EqvGen.symm _ _ h
lemma link_trans (h : Linked p u X Y) (h' : Linked p u Y Z) : Linked p u X Z := Relation.EqvGen.trans _ _ _ h h'

lemma link_of_iso (hX : IsMod p X) (e : X ≅ Y) : Linked p u X Y :=
  link hX ((IsHomologyShift.of_iso e).isMod_iff.1 hX) e.hom fun _ => (tateEqv_def _ _).2 (.of_isIso _)

lemma link_map (F : KSp κ I ⥤ KSp κ I') (hm : ∀ X, IsMod p X → IsMod p (F.obj X))
    (ht : ∀ X Y (f : X ⟶ Y), IsMod p X → IsMod p Y → (∀ a, TateEqv p (u a) f) → ∀ b, TateEqv p (v b) (F.map f))
    (h : Linked p u X Y) : Linked p v (F.obj X) (F.obj Y) := by
  induction h with
  | rel X Y h =>
    obtain ⟨hX, hY, f, h⟩ := h
    exact link (hm X hX) (hm Y hY) _ (ht X Y f hX hY h)
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ h => exact link_symm h
  | trans _ _ _ _ _ h h' => exact link_trans h h'
end

variable (p) in
structure Mover (N : ℕ) (F : GSp ⥤ GSp) : Prop where
  sh : IsHomologyShift p N (𝟭 GSp) F
  te {C : Type} [Group C] {X Y : SingleObj C ⥤ GSp} (f : X ⟶ Y) : Nat.card C = p → IsTateEquivalence p f → IsTateEquivalence p (Functor.whiskerRight f F)

namespace Mover
variable {N M : ℕ} {F G : GSp ⥤ GSp}

lemma id : Mover p 0 (𝟭 GSp) := ⟨.of_iso (.refl _), fun _ _ h => h⟩

lemma comp (h : Mover p N F) (h' : Mover p M G) : Mover p (N + M) (F ⋙ G) :=
  ⟨h.sh.trans (h'.sh.res F), fun f c t => h'.te _ c (h.te f c t)⟩

end Mover

section
variable {G : Type} [Group G] (Φ : GSp × SingleObj G ⥤ GSp)

def tw (q : I ⥤ SingleObj G) : (I ⥤ GSp) ⥤ I ⥤ GSp :=
  Prod.sectL (I ⥤ GSp) q ⋙ prodFunctorToFunctorProd _ _ _ ⋙ each I Φ

abbrev twistAlong (q : I ⥤ SingleObj G) : KSp κ I ⥤ KSp κ I := tw Φ (CategoryTheory.Prod.fst _ _ ⋙ q)

abbrev und : GSp ⥤ GSp := Prod.sectL GSp (SingleObj.star G) ⋙ Φ

variable {Φ} {N : ℕ} (h : Mover p N (und Φ)) (q : I ⥤ SingleObj G)
include h

end

end ArtinAllFields.GammaSpaceModel.Lim
