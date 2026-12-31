import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Defs
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Wick

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Converse MvPolynomial Real

variable {k : Type} [Field k] {ι : Type*} {b B : Poly k} {y y' : ℝ}

theorem mass_eq_sum {s : Finset (Power k →₀ ℕ)} (h : B.support ⊆ s) : mass B = ∑ a ∈ s, ‖B.coeff a‖ :=
  Finset.sum_subset h fun a _ ha => by simpa using ha

@[simp] theorem mass_zero : mass (0 : Poly k) = 0 := by simp [mass]

@[simp] theorem mass_monomial (a : Power k →₀ ℕ) (c : ℂ) : mass (monomial a c) = ‖c‖ := by
  classical
  simp [mass_eq_sum support_monomial_subset]

@[simp] theorem mass_C (c : ℂ) : mass (C c : Poly k) = ‖c‖ := mass_monomial 0 c

@[simp] theorem mass_one : mass (1 : Poly k) = 1 := (mass_C 1).trans norm_one

@[simp] theorem mass_X (x : Power k) : mass (X x : Poly k) = 1 := (mass_monomial _ 1).trans norm_one

@[simp] theorem mass_neg (B : Poly k) : mass (-B) = mass B := by simp [mass]

variable [NumberField k]

namespace HasDegreeLE

theorem mono (h : HasDegreeLE y B) (le : y ≤ y') : HasDegreeLE y' B := fun a ha => (h a ha).trans le

protected theorem zero : HasDegreeLE y (0 : Poly k) := by simp [HasDegreeLE]

protected theorem monomial (a : Power k →₀ ℕ) (c : ℂ) : HasDegreeLE (monomialDegree a) (monomial a c) := fun _ h => by
  rw [Finset.mem_singleton.1 (support_monomial_subset h)]

protected theorem C (c : ℂ) : HasDegreeLE 0 (C c : Poly k) := (HasDegreeLE.monomial 0 c).mono (map_zero _).le

protected theorem one : HasDegreeLE 0 (1 : Poly k) := HasDegreeLE.C 1

protected theorem X (x : Power k) : HasDegreeLE (deg x) (X x : Poly k) := (HasDegreeLE.monomial _ 1).mono (by simp)

protected theorem add (h : HasDegreeLE y b) (h' : HasDegreeLE y B) : HasDegreeLE y (b + B) := fun a ha => by
  classical
  exact (Finset.mem_union.1 (support_add ha)).elim (h a) (h' a)

protected theorem sum {s : Finset ι} {B : ι → Poly k} (h : ∀ i ∈ s, HasDegreeLE y (B i)) : HasDegreeLE y (∑ i ∈ s, B i) :=
  Finset.sum_induction B (HasDegreeLE y) (fun _ _ => HasDegreeLE.add) HasDegreeLE.zero h

protected theorem mul (h : HasDegreeLE y b) (h' : HasDegreeLE y' B) : HasDegreeLE (y + y') (b * B) := fun a ha => by
  classical
  obtain ⟨a, ha₁, a', ha', rfl⟩ := Finset.mem_add.1 (support_mul _ _ ha)
  simpa using add_le_add (h a ha₁) (h' a' ha')

end HasDegreeLE

variable [IsImaginaryQuadratic k]

end AutomorphicGLn.Family
