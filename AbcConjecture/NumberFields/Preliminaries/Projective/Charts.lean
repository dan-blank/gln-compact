module
public import AbcConjecture.NumberFields.Preliminaries.Projective.Defs
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.FiniteType

@[expose] public section

noncomputable section

namespace AbcNumberFields.Projective

open MvPolynomial

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ}

theorem div_mem_chart (y : ι → K) (a c : ι) : y a / y c ∈ chart B y c := by
  exact Algebra.subset_adjoin (Set.mem_range_self a)

theorem mul_mem_piece {y : ι → K} {m n : ℕ} {s t : K} (hs : s ∈ piece B y m) (ht : t ∈ piece B y n) :
    s * t ∈ piece B y (m + n) := by
  unfold piece
  rw [pow_add]
  exact Submodule.mul_mem_mul hs ht

theorem pow_mem_piece (y : ι → K) (c : ι) (m : ℕ) : y c ^ m ∈ piece B y m := by
  exact Submodule.pow_mem_pow _ (Submodule.subset_span (Set.mem_range_self c)) m

instance finiteType_chart [Finite ι] (y : ι → K) (c : ι) : Algebra.FiniteType B (chart B y c) := by
  refine ⟨(Subalgebra.fg_top _).2 ?_⟩
  exact Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩

end AbcNumberFields.Projective
