import Functoriality.SmallRank.PadicGroups.LocalSections.SphericalSection
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  (M : Mp n v ψ)
namespace LA
theorem squareIntegrable_gl_one_character {ι : Type} [Fintype ι] [DecidableEq ι] [Unique ι] (δ : SqInt v ι) (ha : Admis δ.π)
    (hK : ∀ k ∈ IntegralGLSubgroup v ι, δ.π k = 1) : ∃ (χ : ℂ) (x₀ : δ.V), ‖χ‖ = 1 ∧ x₀ ≠ 0 ∧
      (∀ g : GL ι (Fv F v), g.val.det = (unif v).val → δ.π g = χ • 1) ∧ ∀ x, ∃ c : ℂ, x = c • x₀ := by
  have ext : ∀ g g' : GL ι (Fv F v), g.val.det = g'.val.det → g = g' := fun g g' h => by
    ext i j
    rw [det_unique, det_unique] at h
    rw [Subsingleton.elim i default, Subsingleton.elim j default, h]
  let g₀ : GL ι (Fv F v) := ⟨diagonal fun _ => (unif v).val, diagonal fun _ => ((unif v)⁻¹).val,
    by simp, by simp⟩
  have d₀ : GeneralLinearGroup.det g₀ = unif v := Units.ext (by simp [g₀])
  obtain ⟨W, hW, hW'⟩ := ha.2 _ integralGLSubgroup_open
  have : W = ⊤ := eq_top_iff.2 fun x _ => hW' x fun j hj => by simp [hK j hj]
  subst this
  have : FiniteDimensional ℂ δ.V := Submodule.topEquiv.finiteDimensional
  have := δ.irr.1
  obtain ⟨χ, hχ⟩ := Module.End.exists_eigenvalue (δ.π g₀)
  obtain ⟨x₀, hx⟩ := hχ.exists_hasEigenvector
  have e := hx.apply_eq_smul
  have hn : ‖χ‖ = 1 := by
    have h1 := δ.ip_inv g₀ x₀ x₀
    have h2 : δ.ip x₀ x₀ ≠ 0 := fun h => by simpa [h] using δ.ip_pos x₀ hx.2
    rw [e] at h1
    simp only [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply] at h1
    have h3 : χ * starRingEnd ℂ χ = 1 := mul_right_cancel₀ h2 (by rw [one_mul]; linear_combination h1)
    have := congrArg norm h3
    simp only [norm_mul, RCLike.norm_conj, norm_one] at this
    nlinarith [norm_nonneg χ]
  have h0 : χ ≠ 0 := fun h => by simp [h] at hn
  have hz : ∀ k : ℤ, δ.π (g₀ ^ k) x₀ = χ ^ k • x₀ := fun k => by
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih => rw [_root_.zpow_add_one, map_mul, Module.End.mul_apply, e, map_smul, ih, smul_smul,
        zpow_add_one₀ h0, mul_comm]
    | pred k ih =>
      have : δ.π g₀⁻¹ x₀ = χ⁻¹ • x₀ := by
        have := congrArg (δ.π g₀⁻¹) e
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, map_smul] at this
        rw [eq_inv_smul_iff₀ h0, ← this]; rfl
      rw [_root_.zpow_sub_one, map_mul, Module.End.mul_apply, this, map_smul, ih, smul_smul,
        zpow_sub_one₀ h0, mul_comm]
  have hall : ∀ x, ∃ c : ℂ, x = c • x₀ := by
    have := (δ.irr.2 (Submodule.span ℂ {x₀}) fun g x hx' => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx'
      obtain ⟨k, u, hu, eu⟩ := exists_unif_zpow (GeneralLinearGroup.det g)
      have hd : (((g₀ ^ k)⁻¹ * g).val.det) = u.val := by
        rw [← GeneralLinearGroup.val_det_apply, map_mul, map_inv, map_zpow, d₀, eu]; simp
      have hk : (g₀ ^ k)⁻¹ * g ∈ IntegralGLSubgroup v ι := mem_integralGL_iff_norm_det.2 ⟨fun i j => by
        rw [Subsingleton.elim i default, Subsingleton.elim j default, ← det_unique ((g₀ ^ k)⁻¹ * g).val, hd, hu],
        by rw [hd, hu]⟩
      have : g = g₀ ^ k * ((g₀ ^ k)⁻¹ * g) := by simp
      rw [this, map_mul, hK _ hk, mul_one, map_smul, hz]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      ).resolve_left (by simpa using hx.2)
    intro x
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (this ▸ Submodule.mem_top (x := x))
    exact ⟨c, hc.symm⟩
  refine ⟨χ, x₀, hn, hx.2, fun g hg => ?_, hall⟩
  rw [ext g g₀ (by rw [hg, ← d₀]; rfl)]
  ext x
  obtain ⟨c, rfl⟩ := hall x
  simp [e, smul_comm c χ]
end LA
end SymplecticTransfer
