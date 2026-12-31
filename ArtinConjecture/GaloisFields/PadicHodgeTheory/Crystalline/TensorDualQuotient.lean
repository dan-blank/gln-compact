import ArtinConjecture.SolubleLayers.Main.BoundaryPoints.Crystalline
import ArtinConjecture.GaloisFields.PadicHodgeTheory.DualNumberPoints.Tangent
import ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.TrivialSubspace
import ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.TateCohomology

set_option autoImplicit false
set_option maxHeartbeats 800000

open ArtinSoluble.P PadicHodge PadicHodge.W PadicHodge.G
open Module Matrix
open scoped TensorProduct Kronecker

namespace ArtinGaloisProofs.CrystallineTensorDual
noncomputable section
variable {p : ℕ} [Fact p.Prime] {H : Subgroup (Γ p)}
variable {U V U' : Type} [AddCommGroup U] [Module (Qp p) U] [AddCommGroup V] [Module (Qp p) V]
  [AddCommGroup U'] [Module (Qp p) U']
  {ρ : Γ p → Module.End (Qp p) U} {ρ' : Γ p → Module.End (Qp p) V} {ρ₂ : Γ p → Module.End (Qp p) U'}

theorem ofChar_app (μ : Γ p → (Qp p)ˣ) (g : Γ p) (x : Qp p) : ofChar μ g x = (μ g : Qp p) * x := by
  simp [ofChar, twist]

theorem crys_quot [Module.Finite (Qp p) V] (h : IsCrys H ρ) (π : U →ₗ[Qp p] V) (hπ : Function.Surjective π)
    (e : ∀ g ∈ H, ∀ u, π (ρ g u) = ρ' g (π u)) : IsCrys H ρ' := by
  obtain ⟨n, σ, ⟨b, hb⟩, hc⟩ := h
  let b' := Module.finBasis (Qp p) V
  have u : ∀ g ∈ H, IsUnit (LinearMap.toMatrix b' b' (ρ' g)) := fun g hg => by
    have i := ((Module.End.isUnit_iff _).1 ((LinearMap.isUnit_toMatrix_iff b).1 (hb g hg ▸ (σ g).isUnit))).2
    have s : Function.Surjective (ρ' g) := fun v => by
      obtain ⟨u, rfl⟩ := hπ v
      obtain ⟨w, rfl⟩ := i u
      exact ⟨π w, (e g hg w).symm⟩
    rw [LinearMap.isUnit_toMatrix_iff, Module.End.isUnit_iff]
    exact ⟨LinearMap.injective_iff_surjective.2 s, s⟩
  choose! τ hτ using u
  obtain ⟨l, hl⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hπ)
  refine ⟨_, τ, ⟨b', hτ⟩, (PerfectRingCohomology.PhiModuleAlgebra.isCrystallineWithWeights_quotient (S := Set.univ) (q := LinearMap.toMatrix b b' π)
    (s := LinearMap.toMatrix b' b l) ?_ (fun g hg => ?_) ⟨hc, fun _ _ _ => trivial⟩).1⟩
  · rw [← LinearMap.toMatrix_comp, hl, LinearMap.toMatrix_id]
  · rw [hb g hg, hτ g hg, ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
    exact congrArg _ (LinearMap.ext (e g hg))

theorem crys_tensor (h : IsCrys H ρ) (h' : IsCrys H ρ₂) :
    IsCrys H (fun g => TensorProduct.map (ρ g) (ρ₂ g)) := by
  obtain ⟨n, σ, ⟨b, hb⟩, hc⟩ := h
  obtain ⟨m, σ', ⟨b', hb'⟩, hc'⟩ := h'
  choose τ hτ using fun g => show IsUnit (reindex finProdFinEquiv finProdFinEquiv ((σ g).val ⊗ₖ (σ' g).val)) by
    rw [isUnit_iff_isUnit_det, det_reindex_self, det_kronecker]
    exact (((isUnit_iff_isUnit_det _).1 (σ g).isUnit).pow _).mul (((isUnit_iff_isUnit_det _).1 (σ' g).isUnit).pow _)
  refine ⟨_, τ, ⟨(b.tensorProduct b').reindex finProdFinEquiv, fun g hg => ?_⟩,
    ((local_admissibility_laws p).tens n m H σ σ' τ fun g _ => hτ g).1 hc hc'⟩
  rw [hτ g, hb g hg, hb' g hg, ← TensorProduct.toMatrix_map]
  ext i j
  simp [LinearMap.toMatrix_apply]

theorem crys_bilin [Module.Finite (Qp p) V] (h : IsCrys H ρ) (h' : IsCrys H ρ₂) (B : U →ₗ[Qp p] U' →ₗ[Qp p] V)
    (hs : Submodule.span (Qp p) {v | ∃ u u', B u u' = v} = ⊤)
    (e : ∀ g ∈ H, ∀ u u', ρ' g (B u u') = B (ρ g u) (ρ₂ g u')) : IsCrys H ρ' := by
  refine crys_quot (crys_tensor h h') (TensorProduct.lift B) ?_ fun g hg x => ?_
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← hs, Submodule.span_le]
    rintro _ ⟨u, u', rfl⟩
    exact ⟨u ⊗ₜ u', TensorProduct.lift.tmul u u'⟩
  · induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul u u' => rw [TensorProduct.map_tmul, TensorProduct.lift.tmul, TensorProduct.lift.tmul, e g hg]
    | add x y hx hy => simp only [map_add, hx, hy]

theorem crys_char_inv {μ : Γ p → (Qp p)ˣ} (h : IsCrys H (ofChar μ)) : IsCrys H (ofChar μ⁻¹) := by
  let b : Module.Basis (Fin 1) (Qp p) (Qp p) := Module.Basis.singleton (Fin 1) (Qp p)
  obtain ⟨τ, hτ, hc⟩ := ArtinSoluble.Main.CrystallineBoundaryPoints.crys_basis h .id Function.injective_id (fun g _ x => show ofChar μ g x = LinearMap.id (ofChar μ g x) from rfl) b
  let D : LRep p 1 := fun g => GeneralLinearGroup.mkOfDetNeZero (diagonal fun _ => ((μ g)⁻¹ : (Qp p)ˣ).val) (by simp)
  refine ⟨1, D, ⟨b, fun g _ => ?_⟩, ((local_admissibility_laws p).dual 1 H τ D fun g hg => ?_).1 hc⟩
  · change (diagonal fun _ => ((μ g)⁻¹ : (Qp p)ˣ).val : Matrix (Fin 1) (Fin 1) (Qp p)) = _
    ext i j
    fin_cases i; fin_cases j
    simp [b, LinearMap.toMatrix_apply, ofChar_app]
  · have : (τ g)⁻¹.val = diagonal fun _ => ((μ g)⁻¹ : (Qp p)ˣ).val := Units.inv_eq_of_mul_eq_one_right (by
      rw [hτ g hg]; ext i j
      fin_cases i; fin_cases j
      simp [b, Matrix.mul_apply, LinearMap.toMatrix_apply, ofChar_app])
    rw [this, diagonal_transpose]
    rfl

end
end ArtinGaloisProofs.CrystallineTensorDual
