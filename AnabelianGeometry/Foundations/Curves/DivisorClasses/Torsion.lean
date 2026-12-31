import Mathlib
import AnabelianGeometry.Foundations.Curves.DivisorClasses.Principal

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.B PadicSections.G.ThetaVarieties

theorem DivisorClassTorsion.tors {p : ℕ} {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (hUm : IsUniversalDomain p k k Ω)
    {Fk : Type} [Field Fk] [Algebra k Fk] (M : CurveModelData k Ω Fk) (hM : M.ok) (T : ThetaVarietyData k Ω)
    (iJ : T.M ≃+ ↥(B.DegreeZeroDivisors Ω M.C.F)) (hΛ : ∀ X, X ∈ T.Λ ↔ (iJ X : M.C.Dv) ∈ B.Prin Ω M.C.F)
    (X : T.M) (D : HDiv k Fk) (hXD : (iJ X : M.C.Dv) = M.md D) (j : ℕ) :
    j • ZarhinThetaJacobians.cl T X = 0 ↔ j • D ∈ Prin k Fk := by
  have hmd : M.md (j • D) = j • M.md D := map_nsmul (Finsupp.mapDomain.addMonoidHom M.e) j D
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, hΛ, map_nsmul,
    AddSubgroup.coe_nsmul, hXD, ← hmd]
  exact ⟨PrincipalDivisorModelDescent.principal_of_model_principal hUm M hM _, fun h => ZarhinThetaJacobians.mapDomain_mem_Prin M.j M.e hM.2.2.2.2.2.2.2.2 _ h⟩

end PadicSections.G.Mv
