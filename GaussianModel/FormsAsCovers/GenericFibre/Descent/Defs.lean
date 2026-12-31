import GaussianModel.FormsAsCovers.ShearedStability.GoodSheaves.AdditiveBounds
import GaussianModel.FormsAsCovers.RankModules.Heart.RegularObjects
import GaussianModel.Ramanujan.LengthCategory.Homology

noncomputable section
namespace FormsAsCovers.GenericFibreTheory
open CategoryTheory Limits Set RamanujanBound RamanujanBound.Descent FormsAsCovers.Shear.Good
open FormsAsCovers.Labels (Twists)

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] {M M' : Type*} [Category M] [Abelian M] [SemiLength M] [Category M'] [Abelian M'] [SemiLength M'] {ι : Type*}

structure IsWild (t : M → ℝ) (L : ℝ) : Prop where
  nonneg : 0 ≤ L
  super {X Y Z : M} : Short X Y Z → t X + t Z ≤ t Y
  sum (X Y : M) : t (X ⊞ Y) = t X + t Y
  near {X Y : M} (f : X ⟶ Y) : |t X - t Y| ≤ L * isoError f

variable (K : D ⥤ M) (Φ : M ⥤ M') (F : D)

def HasShare (ρ : M' → ℝ) {Z : M'} (z : Z ⟶ Φ.obj (K.obj F)) (μ : ℝ) : Prop :=
  ∀ ⦃G⦄ (q : K.obj F ⟶ G), Epi q → (∀ f : F ⟶ F, ∃ c, q ≫ c = K.map f ≫ q) → ρ (image (z ≫ Φ.map q)) = μ * ρ (Φ.obj G)

variable {σ : Stability D} {J : Type} [Fintype J] {β : ℝ} {size : ℝ → ℕ} (W : Twists σ J β size) (t : D → ℝ) (r g t' : M' → ℝ)

structure Setting [IsTriangulated D] (L : ℝ) : Prop where
  complete : Shear.IsComplete σ
  len_K (X) : len (K.obj X) = ∑ a, σ.rk 0 ((W.T a).obj X)
  len_Φ (X) : len (Φ.obj X) = len X
  r_add : IsAdditive r
  g_add : IsAdditive g
  r_le (X) : |r X| ≤ len X
  g_le (X) : |g X| ≤ len X
  test : Shear.IsTest σ t L
  wild : IsWild t' L
  regular {X} : W.Regular X →
    r (Φ.obj (K.obj X)) = Shear.rank σ X ∧ g (Φ.obj (K.obj X)) = Shear.rank σ ((W.T W.last).obj X) ∧ t' (Φ.obj (K.obj X)) = t X

end FormsAsCovers.GenericFibreTheory
