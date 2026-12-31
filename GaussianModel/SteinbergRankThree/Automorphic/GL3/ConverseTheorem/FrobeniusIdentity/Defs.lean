import Mathlib

namespace AutomorphicGLn.Converse
open Finset

variable {ι A A' R R' : Type*} [LinearOrder ι] [AddCommMonoid A] [AddCommMonoid A'] [CommRing R] [CommRing R']

def frList (g : A → R) : List ι → (ι → A) → R
  | [], _ => 1
  | a :: L, x => g (x a) * frList g L x - ∑ i ∈ L.toFinset, frList g L (x + Pi.single i (x a))

def Fr (g : A → R) (s : Finset ι) (x : ι → A) : R := frList g (s.sort (· ≥ ·)) x

variable (g g' : A → R) (s : Finset ι) (x : ι → A) {a : ι}

@[simp] theorem Fr_empty : Fr g ∅ x = 1 := by simp [Fr, frList]

variable {s} in
theorem notMem_of_lt (h : ∀ i ∈ s, i < a) : a ∉ s := fun m => (h a m).false

variable {s} in
theorem Fr_insert (h : ∀ i ∈ s, i < a) :
    Fr g (insert a s) x = g (x a) * Fr g s x - ∑ i ∈ s, Fr g s (x + Pi.single i (x a)) := by
  rw [Fr, sort_insert (· ≥ ·) (fun i hi => (h i hi).le) (notMem_of_lt h)]
  simp [frList, Fr]

@[simp] theorem Fr_singleton : Fr g {a} x = g (x a) := by simpa using Fr_insert g x (s := ∅) (a := a) (by simp)

def follow (a i : ι) (c : Finset ι) : Finset ι := if i ∈ c then insert a c else c

end AutomorphicGLn.Converse
