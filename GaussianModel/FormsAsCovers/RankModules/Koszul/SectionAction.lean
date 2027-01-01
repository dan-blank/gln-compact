import GaussianModel.FormsAsCovers.RankModules.RationalSubmodules.Main

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Labels.Koszul
open CategoryTheory Limits RamanujanBound

variable {B : Type} [Ring B] {deg fresh scal : ℝ → Set B}

def narrowSpan (fresh scal : ℝ → Set B) (a η : ℝ) : AddSubgroup B :=
  .closure {x | ∃ c ≤ a, c ≤ η ∧ ∃ z ∈ scal (a - c), ∃ n ∈ fresh c, z * n = x}

def IsNarrow (fresh scal : ℝ → Set B) : Prop := ∀ ⦃a η x⦄, 0 < η → x ∈ fresh a → x ∈ narrowSpan fresh scal a η

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {σ : Stability D} {r : ℕ} {P : Perfect D r} {M : D}

variable (P M deg) in
structure Operates where
  act (a b : ℝ) : B →+ ((P.T a).obj M ⟶ (P.T b).obj M)
  mul {a b x} : x ∈ deg (b - a) → ∀ c y, act a b x ≫ act b c y = act a c (y * x)
  twist {a b c a' b'} (h : a + c = a') (k : b + c = b') (x) : (P.T c).map (act a b x) ≫ (P.add M k).hom = (P.add M h).hom ≫ act a' b' x
  unit (c) : (P.T c).map (P.unit.hom.app M) = (P.add M (zero_add c)).hom

namespace Operates
variable (O : Operates deg P M) {a b c c' : ℝ} {x y : B}

def atRow (c a b : ℝ) (x : B) : (P.T a).obj ((P.T c).obj M) ⟶ (P.T b).obj ((P.T c).obj M) :=
  (P.add M rfl).hom ≫ O.act _ _ x ≫ (P.add M rfl).inv

variable {J : Type} [Fintype J] {β : ℝ} {steps : ℝ → ℕ} (fit : P.Fits σ β steps) (d : J → ℝ) (mem : ∀ a, d a ∈ Set.Icc 0 1) {first last : J}
  (zero : d first = 0) (one : d last = 1)

def spread (a b : ℝ) (x : B) : (P.T a).obj (⨁ fun j => (P.T (d j)).obj M) ⟶ (P.T b).obj (⨁ fun j => (P.T (d j)).obj M) :=
  ∑ j, (P.T a).map (biproduct.π _ j) ≫ O.atRow (d j) a b x ≫ (P.T b).map (biproduct.ι (fun j => (P.T (d j)).obj M) j)

@[reassoc] theorem spread_π (j : J) : O.spread d a b x ≫ (P.T b).map (biproduct.π _ j) = (P.T a).map (biproduct.π _ j) ≫ O.atRow (d j) a b x := by
  rw [spread, Preadditive.sum_comp, Fintype.sum_eq_single j fun _ n => by simp [← Functor.map_comp, n]]; simp [← Functor.map_comp]

@[reassoc] theorem ι_spread (j : J) : (P.T a).map (biproduct.ι _ j) ≫ O.spread d a b x =
    O.atRow (d j) a b x ≫ (P.T b).map (biproduct.ι (fun j => (P.T (d j)).obj M) j) := by
  rw [spread, Preadditive.comp_sum, Fintype.sum_eq_single j fun _ n => by simp [← Functor.map_comp_assoc, n.symm]]; simp [← Functor.map_comp_assoc]

variable (sub : ∀ a, fresh a ⊆ deg a) (narrow : IsNarrow fresh scal) (nat : ∀ a b, ∀ z ∈ scal (b - a), ∃ y : P.T a ⟶ P.T b, y.app M = O.act a b z)

end Operates
end FormsAsCovers.Labels.Koszul
