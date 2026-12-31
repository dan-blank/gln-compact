import Mathlib
import AnabelianGeometry.Foundations.Curves.CurveWithForm.Defs

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem reduction_sum_const_mul {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}
    {L1 : IntermediateField K Ω} {s : Sp Ω} {u : ValuationSubring C.F} {rd : u →+* C.F}
    {rp : C.CurvePlace₂ → C.CurvePlace₂} (hRj : C.IsCurveReductionAlong L1 s u rd rp) {ι : Type} [Fintype ι] (v : ι → C.F)
    (hv : ∀ x, v x ∈ C.F₀) (a : ι → Ω) (ha : ∀ x, a x ∈ s.w) :
    ∃ h : (∑ x, algebraMap Ω C.F (a x) * v x) ∈ u,
      rd ⟨_, h⟩ = ∑ x, algebraMap Ω C.F (s.ρ ⟨a x, ha x⟩) * v x := by
  obtain ⟨-, -, h3, h4, -⟩ := hRj
  have hvF : ∀ x, v x ∈ C.FunctionSubfieldOver L1 := fun x => Subfield.subset_closure (Or.inl (hv x))
  choose hv1 hv2 using fun x => h4 (v x) (hvF x)
  choose ha1 ha2 using fun x => h3 (a x) (ha x)
  have hmem : (∑ x, algebraMap Ω C.F (a x) * v x) ∈ u :=
    sum_mem fun x _ => mul_mem (ha1 x) (hv1 x)
  refine ⟨hmem, ?_⟩
  have e : (⟨_, hmem⟩ : u) = ∑ x, ((⟨_, ha1 x⟩ : u) * ⟨_, hv1 x⟩) := by
    apply Subtype.ext; simp
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_mul, ha2 x, hv2 x]

end PadicSections.G.Mv
