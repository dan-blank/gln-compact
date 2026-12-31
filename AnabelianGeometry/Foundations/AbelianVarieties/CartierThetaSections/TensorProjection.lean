import Mathlib
import AnabelianGeometry.Foundations.Curves.CartierOperator.Main
import AnabelianGeometry.Foundations.Curves.CartierStableForms.ConjugateDivisors
import AnabelianGeometry.Foundations.LinearAlgebra.SemilinearMaps.TensorProduct
import AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationByP.Reduction
import AnabelianGeometry.Foundations.AbelianVarieties.CartierThetaSections.Part01
import AnabelianGeometry.Foundations.FieldTheory.LinearDisjointness.Main03

noncomputable section

open Classical

open scoped TensorProduct

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem sum_projection_smul_eq_zero₂ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (L : IntermediateField K Ω) (π : Ω →ₗ[L] L) (ι : Type) [Fintype ι]
    (a : ι → Ω) (x : ι → C.F) (hx : ∀ i, x i ∈ C.FunctionSubfieldOver L) (h0 : ∑ i, a i • x i = 0) :
    ∑ i, ((π (a i) : L) : Ω) • x i = 0 := by
  set e := Fintype.equivFin ι
  have h1 := placeDivisorFirstStatement_holds p K k Ω hp hU C hC L π (Fintype.card ι) (fun j => a (e.symm j))
    (fun j => x (e.symm j)) (fun j => hx _) (by rw [← h0]; exact e.symm.sum_comp (fun i => a i • x i))
  rw [← h1]
  exact (e.symm.sum_comp (fun i => ((π (a i) : L) : Ω) • x i)).symm

end PadicSections.G.Mv
