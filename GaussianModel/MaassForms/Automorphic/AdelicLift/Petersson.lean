import GaussianModel.MaassForms.Automorphic.AdelicLift.LiftToEdges

noncomputable section
namespace Maass.Automorphic.Lift
open Adelic UpperHalfPlane Filter Topology MeasureTheory Set CongruenceSubgroup
open ModularGroup (fd fdo)
open scoped MatrixGroups Pointwise
variable {ℓ : ℕ} [Fact ℓ.Prime] {M N : ℕ}

theorem fd_ae : fd =ᵐ[volume] fdo := by
  refine (ae_le_set.2 ?_).antisymm (.of_forall ModularGroup.fdo_subset_fd)
  rw [volume_eq_lintegral]
  have l (x : ℝ) : volume (Complex.re ⁻¹' {x}) = 0 :=
    (Measure.quasiMeasurePreserving_fst.comp Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving).preimage_null (measure_singleton x)
  refine setLIntegral_measure_zero _ _ (measure_mono_null ?_ (measure_union_null (Measure.addHaar_sphere volume 0 1) (measure_union_null (l (1 / 2)) (l (-(1 / 2))))))
  rintro _ ⟨z, ⟨⟨a, b⟩, n⟩, rfl⟩
  refine a.eq_or_lt.imp (fun e => by simp [Complex.norm_def, ← e]) fun e => eq_or_eq_neg_of_abs_eq (b.eq_of_not_lt fun k => n ⟨e, k⟩)

theorem measurePreserving_int (γ : SL(2, ℤ)) : MeasurePreserving (γ • · : ℍ → ℍ) := measurePreserving_smul (γ : GL (Fin 2) ℝ) volume

end Maass.Automorphic.Lift
