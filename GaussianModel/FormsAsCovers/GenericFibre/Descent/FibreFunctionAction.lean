import GaussianModel.FormsAsCovers.GenericFibre.Descent.Defs

noncomputable section
namespace FormsAsCovers.GenericFibreTheory
open CategoryTheory Limits Set RamanujanBound FormsAsCovers.Shear.Good

variable {C M : Type*} [Category C] [Category M] [Abelian M] {ι : Type*} {X : M} {V : ℕ → M}

def sumLift (f : ∀ l, X ⟶ V l) : ∀ n, X ⟶ sumTo V n
  | 0 => 0
  | n + 1 => biprod.lift (sumLift f n) (f n)

variable [SemiLength M]

def Chain.Lifts (K : C ⥤ M) {G : M} {b : ι → (G ⟶ G)} {ξ S θ} (V : C) (c : Chain b ξ S θ (K.obj V)) : Prop :=
  ∀ T : Finset ι, ↑T ⊆ S → ∃ (B : C) (u : B ⟶ V) (z : ∀ l, K.obj B ⟶ c.Y (l + 1)), len (K.obj V) ≤ RamanujanBound.rank (K.map u) + 2 * θ ∧
    K.map u ≫ c.iso.hom = sumLift (fun l => z l ≫ c.y l ≫ c.p l) c.n ∧ ∀ f ∈ T, ∃ (v : B ⟶ V) (g : ∀ l, K.obj B ⟶ c.Y l),
      (∀ l, g l ≫ c.j l = z l ≫ c.j (l + 1) ≫ b f) ∧ K.map v ≫ c.iso.hom = sumLift (fun l => g l ≫ c.p l) c.n

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] {M' : Type*} [Category M'] [Abelian M'] (K : D ⥤ M) (Φ : M ⥤ M') (F : D)

end FormsAsCovers.GenericFibreTheory
