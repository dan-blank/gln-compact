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

structure IsScalars {R : Type*} [Ring R] (ξ : R) (S : Set R) : Prop where
  unit : IsUnit ξ
  one : 1 ∈ S
  comm : ∀ f ∈ S, Commute ξ f
  koszul : ∀ f ∈ S, ∀ g ∈ S, ∃ a ∈ S, ∃ b ∈ S, f * g = a + b * ξ

def Separated {R : Type*} [Ring R] (n : ℕ) (Λ : Bool → R) : Prop :=
  ∃ (N : ℤ) (k : ℕ → ℤ), N ≠ 0 ∧ ∀ s, ∑ j ∈ .range (n + 1), k j • Λ s ^ j = cond s (N : R) 0

structure Chain {G : M} (b : ι → (G ⟶ G)) (ξ : ι) (S : Set ι) (θ : ℝ) (V : M) where
  n : ℕ
  (Y layer : ℕ → M)
  j (l) : Y l ⟶ G
  (x y : ∀ l, Y (l + 1) ⟶ Y l)
  p (l) : Y l ⟶ layer l
  mono (l) : Mono (j l)
  x_j (l) : x l ≫ j l = j (l + 1)
  y_j (l) : y l ≫ j l = j (l + 1) ≫ b ξ
  exact (l) : ∃ w, (ShortComplex.mk (x l) (p l) w).ShortExact
  iso : V ≅ sumTo layer n
  last : len (Y n) ≤ θ
  spans : ∑ l ∈ .range n, (len (layer l) - RamanujanBound.rank (y l ≫ p l)) ≤ θ
  scalars (T : Finset ι) : ↑T ⊆ S → ∃ (X : ℕ → M) (k : ∀ l, X l ⟶ Y (l + 1)), ∑ l ∈ .range n, (len (Y (l + 1)) - RamanujanBound.rank (k l)) ≤ θ ∧
    ∀ l, ∀ f ∈ T, ∃ g, g ≫ j l = k l ≫ j (l + 1) ≫ b f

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
