import Mathlib
import AnabelianGeometry.Foundations.Families.CurveModels.PoleFunctions
import AnabelianGeometry.Foundations.Curves.FunctionFields.SinglePoleFunction
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.RiemannInequality
import AnabelianGeometry.Foundations.Curves.Curves.Residues.LaurentExpansion
import AnabelianGeometry.Foundations.Curves.Curves.LevelVectors.LargeDegreeDimension

noncomputable section

namespace PadicSections
namespace G
namespace PoleOrderAtPlace

open B

set_option linter.unusedSectionVars false

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

abbrev PlaceMultipleDivisor₄ (c : HPlace k F) (j : ℤ) : HDiv k F := j • Finsupp.single c 1

open Classical in
theorem smul_single_apply (c V : HPlace k F) (j : ℤ) :
    ((j • Finsupp.single c (1 : ℤ) : HDiv k F)) V = if c = V then j else 0 := by
  rw [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply]

theorem Dj_eq_single (c : HPlace k F) (j : ℤ) : PlaceMultipleDivisor₄ c j = Finsupp.single c j := by
  rw [PlaceMultipleDivisor₄, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem mono (c : HPlace k F) {i j : ℤ} (h : i ≤ j) : LSp (PlaceMultipleDivisor₄ c i) ≤ LSp (PlaceMultipleDivisor₄ c j) := by
  apply riemannRochSpace_mono₇
  intro V
  rw [smul_single_apply, smul_single_apply]
  split_ifs <;> omega

theorem poleEx_ne_zero {c : HPlace k F} {j : ℕ} {f : F} (h : HR.PoleEx c j f) : f ≠ 0 := by
  rintro rfl; exact h.2 (Submodule.zero_mem _)

theorem finrank_step (hF : IsFunField k F) (c : HPlace k F) (j : ℤ) :
    Module.finrank k (LSp (PlaceMultipleDivisor₄ c j)) ≤ Module.finrank k (LSp (PlaceMultipleDivisor₄ c (j - 1))) + 1 := by
  have h := PadicSections.V.finrank_add_single_le_succ PadicSections.V.CBaseT_base PadicSections.V.laurentExpansion_at_places hF (PlaceMultipleDivisor₄ c (j - 1)) c
  have e : PlaceMultipleDivisor₄ c (j - 1) + Finsupp.single c 1 = PlaceMultipleDivisor₄ c j := by
    rw [Dj_eq_single, Dj_eq_single, ← Finsupp.single_add, sub_add_cancel]
  rwa [e] at h

theorem lead (hF : IsFunField k F) {g : ℕ} (hg : IsGenus k F (g : ℤ)) {c : HPlace k F} {j : ℕ}
    {f f' : F} (hf : HR.PoleEx c j f) (hf' : HR.PoleEx c j f') :
    ∃ a : k, f - algebraMap k F a * f' ∈ LSp (PlaceMultipleDivisor₄ c ((j : ℤ) - 1)) := by
  have hU : FiniteDimensional k (LSp (PlaceMultipleDivisor₄ c (j : ℤ))) := (hg.1 _).1
  have hWU : LSp (PlaceMultipleDivisor₄ c ((j : ℤ) - 1)) ≤ LSp (PlaceMultipleDivisor₄ c (j : ℤ)) := mono c (by omega)
  have hlt : LSp (PlaceMultipleDivisor₄ c ((j : ℤ) - 1)) < LSp (PlaceMultipleDivisor₄ c ((j : ℤ) - 1)) ⊔ Submodule.span k {f'} :=
    lt_of_le_of_ne le_sup_left (fun h => hf'.2 (by
      rw [h]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self f')))
  have hle : LSp (PlaceMultipleDivisor₄ c ((j : ℤ) - 1)) ⊔ Submodule.span k {f'} ≤ LSp (PlaceMultipleDivisor₄ c (j : ℤ)) :=
    sup_le hWU ((Submodule.span_singleton_le_iff_mem _ _).2 hf'.1)
  have hS : FiniteDimensional k ↥(LSp (PlaceMultipleDivisor₄ c ((j : ℤ) - 1)) ⊔ Submodule.span k {f'}) :=
    Submodule.finiteDimensional_of_le hle
  have heq : LSp (PlaceMultipleDivisor₄ c ((j : ℤ) - 1)) ⊔ Submodule.span k {f'} = LSp (PlaceMultipleDivisor₄ c (j : ℤ)) := by
    by_contra hne
    have h1 := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hne)
    have h3 := Submodule.finrank_lt_finrank_of_lt hlt
    have h4 := finrank_step hF c (j : ℤ)
    omega
  have hfm : f ∈ LSp (PlaceMultipleDivisor₄ c ((j : ℤ) - 1)) ⊔ Submodule.span k {f'} := by rw [heq]; exact hf.1
  obtain ⟨w, hw, z, hz, rfl⟩ := Submodule.mem_sup.1 hfm
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
  refine ⟨a, ?_⟩
  rw [← Algebra.smul_def, add_sub_cancel_right]; exact hw

end PoleOrderAtPlace
end G
end PadicSections
