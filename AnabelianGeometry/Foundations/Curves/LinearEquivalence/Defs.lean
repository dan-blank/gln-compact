import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

namespace PadicSections
namespace G

open B

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

def Lrh (l : ℕ) (i : ℤ) : ℤ := (2 * i + l) / (2 * l)

theorem Lrh_zero (l : ℕ) : Lrh l 0 = 0 := by
  unfold Lrh
  rcases Nat.eq_zero_or_pos l with h | h
  · subst h; simp
  · apply Int.ediv_eq_zero_of_lt <;> omega

noncomputable def DivisorCoefficientRounding (l : ℕ) (j : ℤ) (D : HDiv k F) : HDiv k F :=
  Finsupp.mapRange (fun n => Lrh l (j * n)) (by simp [Lrh_zero]) D

def HasNonzeroRiemannRochSpace (BB v : HDiv k F) : Prop := LSp (BB + v) ≠ ⊥

def IsNewPartOrdinary (l : ℕ) (BB D : HDiv k F) : Prop :=
  ∀ j : ℤ, ¬ (l : ℤ) ∣ j → LSp (BB + DivisorCoefficientRounding l j D) = ⊥

def IsReducedDivisor₂ (D : HDiv k F) : Prop := ∀ V, D V = 1 ∨ D V = -1 ∨ D V = 0

def IsHalfCanonicalDivisor (BB : HDiv k F) : Prop :=
  ∃ g : ℤ, ∀ D : HDiv k F, FiniteDimensional k (LSp D) ∧
    (Module.finrank k (LSp D) : ℤ) - Module.finrank k (LSp (2 • BB - D)) = D.deg + 1 - g

end

structure DisjointReducedDivisorNormalForm (l : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F] where
  E : ℕ → HDiv k F
  red : ∀ c, IsReducedDivisor₂ (E c)
  deg0 : ∀ c, (E c).deg = 0
  disj : ∀ c c' V, c ≠ c' → E c V ≠ 0 → E c' V = 0
  range : ∀ c, (c = 0 ∨ l < 2 * c) → E c = 0

namespace DisjointReducedDivisorNormalForm
variable {l : ℕ} {k F : Type} [Field k] [Field F] [Algebra k F]

noncomputable def sum (N : DisjointReducedDivisorNormalForm l k F) : HDiv k F := ∑ c ∈ Finset.range l, (c : ℤ) • N.E c

noncomputable def M (N : DisjointReducedDivisorNormalForm l k F) (D : HDiv k F) (j : ℕ) : HDiv k F :=
  (j : ℤ) • D + ∑ c ∈ Finset.range l, Lrh l ((j : ℤ) * c) • N.E c

end DisjointReducedDivisorNormalForm

end G
end PadicSections
