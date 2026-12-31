import GaussianModel.Cohomology.Family.Smooth.PolynomialAction
import GaussianModel.Cohomology.Family.Smooth.Yoneda
import GaussianModel.Cohomology.Classes.Sheaf.Main
import GaussianModel.Ramanujan.Variety.Koszul.LeftResolution
import GaussianModel.Ramanujan.Variety.CechCohomology.ProjectiveSpace
import GaussianModel.Cohomology.Classes.LineBundles.ProductWithSpace

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace GaussianCohomology.Family.Smooth
open Filter Finset Function CategoryTheory RamanujanBound RamanujanBound.Variety RamanujanBound.Variety.Rep TensorProduct
open GaussianFoundations.Laurent (OpField)
variable {k R J : Type} [Field k] [Fintype J] [OpField R] [Algebra k R] {E F G : (space k J).Rep R} {a b n : ℤ}

variable (k J) in
def axes : (space k J).System J := ⟨(1 : ℤ), MvPolynomial.X, (ordinary_space k _).mem, Ideal.le_radical.trans (ordinary_space k _).irr.le⟩

theorem add_axes (a : ℤ) (m : ℕ) : HAdd.hAdd (α := (space k J).G) a (m • (axes k J).deg) = (a + m : ℤ) := congrArg (a + ·) (nsmul_one (A := ℤ) m)

variable (E n) in
def GoodFrom : Prop := ∀ a ≥ n, E.Good a

theorem GoodFrom.regular (h : GoodFrom E n) (l : n ≤ a) : E.Regular (axes k J).deg a := fun m => by rw [add_axes]; exact h _ (by omega)

theorem GoodFrom.gen (h : GoodFrom E n) (l : n + Fintype.card J ≤ a) (l' : a ≤ b) {x : E} (m : x ∈ E.deg b) : x ∈ E.spanDeg {a} := by
  obtain ⟨c, rfl⟩ := Int.le.dest l'
  have := (h.regular (le_sub_right_of_add_le l)).mem_spanDeg (Nat.le_succ _) (Nat.le_add_right _ c) (m := x)
  simp only [add_axes] at this
  simpa using this (by simpa [← add_assoc])

theorem Tame.of_equiv {V : ℤ → Type} [∀ a, AddCommGroup (V a)] [∀ a, Module R (V a)] [∀ a, Module.Finite R (V a)] [∀ a, Module.Projective R (V a)]
    (e : ∀ a : ℤ, V a ≃ₗ[R] E.Part a) : Tame E := ⟨fun a => .equiv (e a), fun a => .of_equiv (e a)⟩

theorem Tame.left [Tame F] [Tame G] {u : E ⟶ F} {v : F ⟶ G} (i : Injective u.hom) (e : Exact u.hom v.hom) : Tame E :=
  .of_equiv (V := fun a => (v.part a).ker) fun a => (LinearEquiv.ofInjective _ (part_injective i a) ≪≫ₗ .ofEq _ _ (part_exact e a).linearMap_ker_eq.symm).symm

theorem Tame.right [Tame E] [Tame F] {u : E ⟶ F} {v : F ⟶ G} (e : Exact u.hom v.hom) (s : Surjective v.hom) : Tame G :=
  .of_equiv (V := fun a => _ ⧸ (u.part a).range) fun a => (part_exact e a).linearEquivOfSurjective (part_surjective s a)

instance [Tame E] : Tame (E.twist b) := .of_equiv (V := fun a => E.Part (a + b)) fun a => (E.twistPart b a).symm

variable (V : Type) [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]

variable (k J) in
structure IsFreeOn (L : (space k J).Rep R) (n : ℤ) (g : V →ₗ[R] L) : Prop where
  tame : Tame L
  good : GoodFrom L n
  mem (v : V) : g v ∈ L.deg n
  gen (a : ℤ) : ∀ x ∈ L.deg a, ∃ w : Mono J (a - n) → V, ∑ m, xm k m.1 • g (w m) = x
  coef (m : J →₀ ℕ) : ∃ c : L →+ V, ∀ v, c (xm k m • g v) = v ∧ ∀ l ≠ m, c (xm k l • g v) = 0
  desc {E : (space k J).Rep R} (f : V →ₗ[R] E.Part n) : ∃ u : L ⟶ E, ∀ v, u (g v) = (f v).1

variable {V} {L : (space k J).Rep R} {g : V →ₗ[R] L} (h : IsFreeOn k J V L n g)
include h
omit [Module k V] [IsScalarTower k R V]

theorem IsFreeOn.low {x : L} (d : x ∈ L.deg a) (l : a < n) : x = 0 :=
  let ⟨_, e⟩ := h.gen a x d; e ▸ sum_eq_zero fun m _ => by have := m.2; rw [wt_eq] at this; omega

end GaussianCohomology.Family.Smooth
