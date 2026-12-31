import Mathlib

namespace FontaineMazurTheory

universe u v

section
variable {O : Type u} {A : Type v} [CommRing O] [CommRing A] [Algebra O A]

def mA (𝒜 : ℕ → Submodule O A) (ϖ : O) : Ideal A :=
  Ideal.span ({algebraMap O A ϖ} ∪ {a | ∃ d, 1 ≤ d ∧ a ∈ 𝒜 d})

def specializationIdeal (T : A) (π : O) (m : ℕ) : Ideal A := Ideal.span {T - algebraMap O A (π ^ m)}

abbrev B (T : A) (π : O) (m : ℕ) : Type v := A ⧸ specializationIdeal T π m

def uniformizerIrrelevantIdealImage (𝒜 : ℕ → Submodule O A) (ϖ : O) (T : A) (π : O) (m : ℕ) : Ideal (B T π m) :=
  (mA 𝒜 ϖ).map (Ideal.Quotient.mk (specializationIdeal T π m))

abbrev Fib (ϖ : O) (T : A) : Type v := A ⧸ Ideal.span {algebraMap O A ϖ, T - 1}

structure Hyp (𝒜 : ℕ → Submodule O A) (ϖ : O) (T : A) (m : ℕ) (c : Oˣ) (e : ℕ) : Prop where
  unif : Irreducible ϖ
  gen : ∃ s : Finset A, (∀ g ∈ s, ∃ d, 1 ≤ d ∧ g ∈ 𝒜 d) ∧ Algebra.adjoin O (s : Set A) = ⊤
  zero_inj : Function.Injective (algebraMap O A)
  zero_surj : ∀ a ∈ 𝒜 0, ∃ r : O, algebraMap O A r = a
  reg : algebraMap O A ϖ ∈ nonZeroDivisors A
  T_mem : T ∈ 𝒜 m
  m_pos : 1 ≤ m
  e_pos : 1 ≤ e
  T_reg : Ideal.Quotient.mk (Ideal.span {algebraMap O A ϖ}) T ∈
    nonZeroDivisors (A ⧸ Ideal.span {algebraMap O A ϖ})

end

end FontaineMazurTheory
