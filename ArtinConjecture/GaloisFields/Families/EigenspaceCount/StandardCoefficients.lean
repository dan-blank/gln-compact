import ArtinConjecture.GaloisFields.Statements.CohomologyComparison.OccurrenceAndCuspidalPoints
import ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.WeightComparison
import ArtinConjecture.GaloisFields.Families.LevelComparison.CoefficientStability
import ArtinConjecture.GaloisFields.Families.CoefficientLattice.FinitelyGenerated
import ArtinConjecture.GaloisFields.Families.FibreComparison.Dimension
set_option autoImplicit false
set_option linter.unusedSectionVars false
open CategoryTheory NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GenEigenspaceTensorSums
open ArtinGalois.Fam
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B}

theorem exists_sig (W0 : BasicWeightData D) : ∃ (m : ℕ) (σ : Representation ℂ (GL (Fin D.N) D.K) (Fin m → ℂ)),
    ArtinGalois.CuspidalCohomologyInputs.SigOfV D (basic D) σ := by
  obtain ⟨W, hW⟩ : ∃ W : LowestWeightDataChoice D (basic D), W = WFb W0 := ⟨_, rfl⟩
  haveI : Finite (Fac D) := ArtinGaloisProofs.LatticeIntegralStability.finite_Fac
  haveI := Fintype.ofFinite (Fac D)
  let ρ : GL (Fin D.N) D.K →* Module.End (Ql B.p) (WeylModuleTensorSpan W) :=
    { toFun := fun γ => (weylModuleRationalRepresentation D W γ).restrict (ArtinGalois.Fam.vSStab_holds B D (basic D) W γ)
      map_one' := LinearMap.ext fun x => Subtype.ext (by simp [LinearMap.restrict_apply])
      map_mul' := fun a b => LinearMap.ext fun x => Subtype.ext (by simp [LinearMap.restrict_apply]) }
  haveI : Module.Finite (Ql B.p) (AmbientWeightTensorSpace W) := by
    subst hW
    exact Module.Finite.of_basis (ArtinGaloisProofs.CoefficientLatticeFiniteness.bV W0)
  haveI : Module.Free (Ql B.p) (WeylModuleTensorSpan W) := Module.Free.of_divisionRing (K := Ql B.p) (V := WeylModuleTensorSpan W)
  haveI : Module.Finite (Ql B.p) (WeylModuleTensorSpan W) := FiniteDimensional.finiteDimensional_submodule (WeylModuleTensorSpan W)
  let b := Module.finBasis (Ql B.p) (WeylModuleTensorSpan W)
  let ea : (Fin (Module.finrank (Ql B.p) (WeylModuleTensorSpan W)) → ℂ) ≃+ WeylModuleTensorSpan W :=
    (AddEquiv.piCongrRight fun _ => B.iC.symm.toAddEquiv).trans b.equivFun.symm.toAddEquiv
  have hea : ∀ (z : ℂ) v, ea (z • v) = B.iC.symm z • ea v := by
    intro z v
    show b.equivFun.symm (fun a => B.iC.symm ((z • v) a)) = B.iC.symm z • b.equivFun.symm (fun a => B.iC.symm (v a))
    rw [← map_smul]
    congr 1
    funext a
    simp
  let τ : GL (Fin D.N) D.K → ((Fin (Module.finrank (Ql B.p) (WeylModuleTensorSpan W)) → ℂ) →ₗ[ℂ]
      (Fin (Module.finrank (Ql B.p) (WeylModuleTensorSpan W)) → ℂ)) := fun γ =>
    { toFun := fun v => ea.symm (ρ γ (ea v))
      map_add' := fun u v => by rw [map_add, map_add, map_add]
      map_smul' := fun z v => by
        apply ea.injective
        rw [RingHom.id_apply, ea.apply_symm_apply, hea, hea, ea.apply_symm_apply, map_smul] }
  refine ⟨_, { toFun := τ, map_one' := ?_, map_mul' := ?_ }, W, ea, fun z v => ?_, fun γ v => ?_⟩
  · refine LinearMap.ext fun v => ?_
    show ea.symm (ρ 1 (ea v)) = v
    rw [map_one, Module.End.one_apply, ea.symm_apply_apply]
  · intro a c
    refine LinearMap.ext fun v => ?_
    show ea.symm (ρ (a * c) (ea v)) = ea.symm (ρ a (ea (ea.symm (ρ c (ea v)))))
    rw [ea.apply_symm_apply, map_mul, Module.End.mul_apply]
  · rw [hea]; rfl
  · show ((ea (ea.symm (ρ γ (ea v))) : WeylModuleTensorSpan W) : AmbientWeightTensorSpace W) = _
    rw [ea.apply_symm_apply]
    rfl

variable {c : Coef B} {H : Type}

end ArtinGaloisProofs.GenEigenspaceTensorSums
