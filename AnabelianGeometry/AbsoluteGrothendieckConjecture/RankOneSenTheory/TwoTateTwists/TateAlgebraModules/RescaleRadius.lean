import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.LatticeDescent.PrincipalIdealDomain
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.GaussNorm
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.CyclotomicRadii
import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.PadicComplexField

namespace AbsoluteGrothendieck.AbelRelationTateTwists.U.TateAlgebraModules

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries Filter Topology

noncomputable section

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]

theorem norm_coeff_rescale_mul_weight_eq (c : F) {r r' : ℝ} (hc : ‖c‖ * r' = r) (f : MvPowerSeries (Fin 1) F)
    (t : Fin 1 →₀ ℕ) :
    ‖coeff t (rescale (fun _ => c) f)‖ * t.prod ((fun _ : Fin 1 => r') · ^ ·) =
      ‖coeff t f‖ * t.prod ((fun _ : Fin 1 => r) · ^ ·) := by
  rw [coeff_rescale, norm_mul]
  simp only [Finsupp.prod]
  rw [norm_prod]
  simp only [norm_pow]
  rw [← hc]
  simp only [mul_pow, Finset.prod_mul_distrib]
  ring

theorem rescale_restr (c : F) {r r' : ℝ} (hc : ‖c‖ * r' = r) (f : MvPowerSeries (Fin 1) F) :
    IsRestricted (fun _ : Fin 1 => r') (rescale (fun _ => c) f) ↔ IsRestricted (fun _ : Fin 1 => r) f := by
  unfold IsRestricted
  simp only [norm_coeff_rescale_mul_weight_eq c hc f]

theorem rescale_inv_rescale_fin_one (c : F) (hc0 : c ≠ 0) (f : MvPowerSeries (Fin 1) F) :
    rescale (fun _ => c⁻¹) (rescale (fun _ => c) f) = f := by
  rw [rescale_rescale]
  have : ((fun _ : Fin 1 => c) * fun _ => c⁻¹) = 1 := by funext; simp [hc0]
  rw [this, rescale_one, RingHom.id_apply]

theorem rescale_inv' (c : F) (hc0 : c ≠ 0) (f : MvPowerSeries (Fin 1) F) :
    rescale (fun _ => c) (rescale (fun _ => c⁻¹) f) = f := by
  have := rescale_inv_rescale_fin_one c⁻¹ (inv_ne_zero hc0) f
  rwa [inv_inv] at this

def tateRescaleEquiv (c : F) {ρ : ℝ} (hc : ‖c‖ = ρ) (hρ : 0 < ρ) :
    polyradiusTateAlgebra F 1 (fun _ => ρ) ≃+* polyradiusTateAlgebra F 1 (fun _ => (1 : ℝ)) where
  toFun f := ⟨rescale (fun _ => c) f, (rescale_restr c (by rw [hc, mul_one]) _).2 f.2⟩
  invFun g := ⟨rescale (fun _ => c⁻¹) g, (rescale_restr c⁻¹
    (by rw [norm_inv, hc, inv_mul_cancel₀ hρ.ne']) _).2 g.2⟩
  left_inv f := Subtype.ext (rescale_inv_rescale_fin_one c (by rintro rfl; simp at hc; linarith) f)
  right_inv g := Subtype.ext (rescale_inv' c (by rintro rfl; simp at hc; linarith) g)
  map_mul' f g := Subtype.ext (map_mul _ _ _)
  map_add' f g := Subtype.ext (map_add _ _ _)

end

end AbsoluteGrothendieck.AbelRelationTateTwists.U.TateAlgebraModules
