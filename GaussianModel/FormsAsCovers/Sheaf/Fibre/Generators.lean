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

def Gen.size (a : Gen J X) : ℝ := 2 * len a.U - len (J.obj a.A)

theorem exc_epi_comp_right {U V Y : C} (u : U ⟶ X) (e : V ⟶ Y) [Epi e] (j) : exc u (e ≫ j) = exc u j := by rw [exc, Category.assoc, rank_epi_comp, exc]

theorem exc_epi_comp_left {U V Y : C} (u : U ⟶ X) (e : V ⟶ Y) [Epi e] (j) : exc (e ≫ j) u = exc j u := by
  linarith [rank_add_exc_comm (e ≫ j) u, rank_add_exc_comm j u, exc_epi_comp_right u e j, rank_epi_comp e j]

variable (act : S → (E ⟶ E)) (y : S) (is : ∀ A, Gen J (E.obj A) → Prop)

structure Gens (ε : ℝ) : Prop where
  epi {A a} : is A a → Epi a.ρ
  desc {A a Z} (g : _ ⟶ Z) : is A a → a.u ≫ g = 0 → ∃ φ, a.ρ ≫ φ = a.u ≫ (act y).app A ≫ g
  sum {A B D} (f : A ⟶ D) (f' : B ⟶ D) {a b} : is A a → is B b → ∃ c, is D c ∧ len c.U ≤ rank c.u + ε ∧ a.Maps c (E.map f) ∧ b.Maps c (E.map f') ∧
    ∀ {Z} (g : _ ⟶ Z), rank (c.u ≫ g) ≤ rank ((a.u ≫ E.map f) ≫ g) + rank ((b.u ≫ E.map f') ≫ g)
  ex {A Y Z θ} (j : Y ⟶ E.obj A) (k : Z ⟶ E.obj A) : Mono j → (∀ f, exc k (j ≫ (act f).app A) ≤ θ) →
    ∃ a, is A a ∧ len a.U ≤ rank a.u + ε ∧ exc k a.u ≤ θ + ε ∧ 2 * len Y + exc j (j ≫ (act y).app A) ≤ a.size + 3 * θ + ε

variable [Abelian K'] [SemiLength K']

def Reaches {A Z} (k : Z ⟶ E.obj A) (s δ : ℝ) : Prop :=
  ∃ (B : K') (t : A ⟶ B) (a : _), is B a ∧ isoError t ≤ 0 ∧ len a.U ≤ rank a.u ∧ exc (k ≫ E.map t) a.u ≤ δ ∧ s ≤ a.size + δ

def Saturated : Prop := ∀ {A Z} (k : Z ⟶ E.obj A) {s}, (∀ δ > 0, Reaches is k s δ) → Reaches is k s 0

variable {act y is} [E.Additive]

omit [SemiLength K'] in
theorem Gens.push (h : Gens act y is 0) {A B} (t : A ⟶ B) {a} (m : is A a) (l : len a.U ≤ rank (a.u ≫ E.map t)) :
    ∃ c, is B c ∧ len c.U ≤ rank c.u ∧ a.size ≤ c.size ∧ ∀ {Z} (k : Z ⟶ _), exc k c.u ≤ exc k (a.u ≫ E.map t) := by
  obtain ⟨c, n, mono, ⟨w, v, e, k⟩, -, le⟩ := h.sum t 0 m m
  refine ⟨c, n, by simpa using mono, ?_, fun k => by simpa [exc] using le (cokernel.π k)⟩
  have := h.epi n
  have r := rank_sylvester w c.ρ
  rw [k, rank_of_epi c.ρ] at r
  rw [← e] at l
  unfold Gen.size
  linarith [rank_comp_le_mid a.ρ (J.map v), rank_comp_le_left w c.u, rank_le_tgt w]

variable (E) in
structure Descends (E' : NullSerreQuotient K' ⥤ NullSerreQuotient C) where
  iso (X : K') : (Q C).obj (E.obj X) ≅ E'.obj ((Q K').obj X)
  natural {X Y : K'} (f : X ⟶ Y) : (iso X).hom ≫ E'.map ((Q K').map f) = (Q C).map (E.map f) ≫ (iso Y).hom

variable [Abelian K] [SemiLength K] {E' : NullSerreQuotient K' ⥤ NullSerreQuotient C} {J' : NullSerreQuotient K ⥤ NullSerreQuotient C} (α : Descends E E') (β : Descends J J')

abbrev Gen.down {X A} (a : Gen J (E.obj X)) (e : (Q K').obj X ≅ A) : Gen J' (E'.obj A) :=
  ⟨_, _, (Q C).map a.u ≫ (α.iso X).hom ≫ E'.map e.hom, (Q C).map a.ρ ≫ (β.iso a.A).hom⟩

variable (is) in
def Down (A) (a : Gen J' (E'.obj A)) : Prop := ∃ X b e, is X b ∧ b.down α β e = a

theorem exists_image {Z : NullSerreQuotient C} (k : Z ⟶ (Q C).obj X) : ∃ (Y : C) (j : Y ⟶ X), ∀ {V W} (m : _ ⟶ W) (u : V ⟶ W), exc (k ≫ m) u = exc ((Q C).map j ≫ m) u := by
  obtain ⟨Z, rfl⟩ := NullSerreQuotient.obj_surjective Z
  obtain ⟨Y, j, s, _, e⟩ := NullSerreQuotient.exists_rightFraction k
  exact ⟨Y, j, fun m u => by rw [← e, Category.assoc, exc_epi_comp_left _ ((Q C).map s)]⟩

end FormsAsCovers.Sheaf.Fibre
