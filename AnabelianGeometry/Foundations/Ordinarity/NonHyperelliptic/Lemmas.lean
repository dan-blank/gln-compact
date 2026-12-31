import Mathlib
import AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.TraceStatements

universe u

namespace PadicSections
namespace O
open PadicSections.B

noncomputable def DivisorPolePart₂ {k F : Type u} [Field k] [Field F] [Algebra k F] (D : HDiv k F) :
    HDiv k F :=
  Finsupp.mapRange (fun n : ℤ => max (-n) 0) (by simp) D

def UniformizersExist : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F →
    ∀ V : HPlace k F, ∃ t : F, IsUnif V t

def PoleDegreeEqFieldDegree : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F →
    ∀ f : F, Transcendental k f → (∃ D : HDiv k F, IsDivOf k F f D) ∧
      ∀ D : HDiv k F, IsDivOf k F f D →
        FiniteDimensional (IntermediateField.adjoin k {f}) F ∧
        (Module.finrank (IntermediateField.adjoin k {f}) F : ℤ) = (DivisorPolePart₂ D).deg

def RiemannRochLargeDegreeUpperBound : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → ∀ D : HDiv k F, 2 * g - 1 ≤ D.deg →
      (Module.finrank k (LSp D) : ℤ) ≤ D.deg + 1 - g

section Lem

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem poleDivisor_apply₃ (D : HDiv k F) (V : HPlace k F) : DivisorPolePart₂ D V = max (-(D V)) 0 := by
  simp [DivisorPolePart₂]

theorem mem_lSp_of_inL {f : F} {D : HDiv k F} (h : InL D f) : f ∈ LSp D :=
  Submodule.subset_span h

theorem pole_ge (D : HDiv k F) (V : HPlace k F) : -(DivisorPolePart₂ D V) ≤ D V := by
  rw [poleDivisor_apply₃]; have := le_max_left (-(D V)) 0; linarith

theorem poleDivisor_nonneg₂ (D : HDiv k F) (V : HPlace k F) : 0 ≤ DivisorPolePart₂ D V := by
  rw [poleDivisor_apply₃]; exact le_max_right _ _

theorem exists_inL_not_mem_range_of_two_le_finrank {D : HDiv k F} (h : 2 ≤ Module.finrank k (LSp D)) :
    ∃ f : F, InL D f ∧ f ∉ Set.range (algebraMap k F) := by
  by_contra hc
  push Not at hc
  have hle : LSp D ≤ Submodule.span k {(1 : F)} := by
    rw [LSp, Submodule.span_le]
    intro f hf
    obtain ⟨c, rfl⟩ := hc f hf
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    exact ⟨c, by rw [Algebra.algebraMap_eq_smul_one]⟩
  have h1 := Submodule.finrank_mono hle
  have h2 := finrank_span_le_card (R := k) ({1} : Set F)
  simp only [Set.toFinset_singleton, Finset.card_singleton] at h2
  omega

end Lem

end O
end PadicSections
