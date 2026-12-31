import Mathlib
import AnabelianGeometry.Foundations.Curves.RegularDifferentials.EvaluationMap

noncomputable section

open Classical

namespace PadicSections.G.Mv.DualDifferentialBasis

open PadicSections.G.ThetaVarieties PadicSections.B PadicSections.G.Mv.SubspaceAvoidance PadicSections.G.Mv.PointDivisorDegreeEll PadicSections.G.Mv.RationalPointChoice PadicSections.G.Mv.DifferentialKernelMembership
  PadicSections.G.Mv.DifferentialEvaluationMap

section
variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] {C : Cv K Ω}

theorem bij (hU : IsUniversalDomain p K k Ω) (hC : C.IsCurveModel) (hΩ : IsAlgClosed Ω) (Δ : CoordinateDerivation₂ C)
    {E : Fin C.g → C.CurvePlace₂} (hE : Function.Injective E) {v : C.F} (hvu : ∀ i, IsUnif (E i) v)
    (hK0 : C.ℓ (Δ.K₀ - ∑ i, C.pnt (E i)) = 0) :
    Function.Bijective (ev hC.1 hΩ Δ E v hvu) := by
  have hFD : FiniteDimensional Ω (Δ.FormsWithBoundedPoles 0) := (hC.2.1.1 (Δ.K₀ + 0)).1
  have hFD0 : FiniteDimensional Ω (LSp (Δ.K₀ - ∑ i, C.pnt (E i))) :=
    (hC.2.1.1 (Δ.K₀ - ∑ i, C.pnt (E i))).1
  have hinj : Function.Injective (ev hC.1 hΩ Δ E v hvu) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hm := ker_mem hC.1 hΩ Δ hE hvu x.2 (fun j => by
      have := congrFun hx j
      rwa [ev_apply] at this)
    have h0 : LSp (Δ.K₀ - ∑ i, C.pnt (E i)) = ⊥ := Submodule.finrank_eq_zero.1 hK0
    rw [h0, Submodule.mem_bot] at hm
    exact Subtype.ext hm
  have hrk : Module.finrank Ω (Δ.FormsWithBoundedPoles 0) = Module.finrank Ω (Fin C.g → Ω) := by
    rw [Module.finrank_fin_fun, ← ell_K hU hC Δ]
    have e : Δ.FormsWithBoundedPoles 0 = LSp Δ.K₀ := by
      show LSp (Δ.K₀ + 0) = _
      rw [add_zero]
    unfold Cv.ℓ
    rw [e]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrk).1 hinj⟩

end

end PadicSections.G.Mv.DualDifferentialBasis
