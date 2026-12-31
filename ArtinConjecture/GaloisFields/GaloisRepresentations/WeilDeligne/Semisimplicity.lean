import ArtinConjecture.GaloisFields.Statements.LocalLemmas.JacquetModuleHypotheses
set_option autoImplicit false
open scoped Classical Pointwise Matrix
noncomputable section
namespace ArtinGaloisProofs.InertiaFiniteSemisimple

theorem compl_of_finite {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (σ : G →* Module.End ℂ V) (S : Submodule ℂ V) (hS : ∀ g y, y ∈ S → σ g y ∈ S)
    (p : Module.End ℂ V) (hp : LinearMap.IsProj S p) (hf : (Set.range fun g => σ g * p * σ g⁻¹).Finite) :
    ∃ S' : Submodule ℂ V, (∀ g y, y ∈ S' → σ g y ∈ S') ∧ IsCompl S S' := by
  let O := hf.toFinset
  let q : Module.End ℂ V := (O.card : ℂ)⁻¹ • ∑ X ∈ O, X
  have hproj : ∀ X ∈ O, LinearMap.IsProj S X := by
    intro X hX
    obtain ⟨g, rfl⟩ := hf.mem_toFinset.1 hX
    refine ⟨fun y => hS g _ (hp.map_mem _), fun y hy => ?_⟩
    simp only [Module.End.mul_apply, hp.map_id _ (hS g⁻¹ y hy)]
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have hne : (O.card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨p, hf.mem_toFinset.2 ⟨1, by simp⟩⟩)
  have hq : LinearMap.IsProj S q := by
    refine ⟨fun y => ?_, fun y hy => ?_⟩
    · simp only [q, LinearMap.smul_apply, LinearMap.sum_apply]
      exact S.smul_mem _ (S.sum_mem fun X hX => (hproj X hX).map_mem y)
    · simp only [q, LinearMap.smul_apply, LinearMap.sum_apply]
      rw [Finset.sum_congr rfl fun X hX => (hproj X hX).map_id y hy, Finset.sum_const,
        ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hne, one_smul]
  have hcomm : ∀ g, σ g * q = q * σ g := by
    intro g
    simp only [q, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
    congr 1
    have mem : ∀ g X, X ∈ O → σ g * X * σ g⁻¹ ∈ O := by
      intro g X hX
      obtain ⟨h, rfl⟩ := hf.mem_toFinset.1 hX
      exact hf.mem_toFinset.2 ⟨g * h, by simp only [mul_inv_rev, map_mul, mul_assoc]⟩
    refine Finset.sum_nbij' (fun X => σ g * X * σ g⁻¹) (fun X => σ g⁻¹ * X * σ g⁻¹⁻¹) (mem g) (mem g⁻¹) ?_ ?_ ?_
    all_goals intro X _
    · simp only [inv_inv, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
      rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    · simp only [inv_inv, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
      rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
    · simp only [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
  refine ⟨LinearMap.ker q, fun g y hy => ?_, hq.isCompl⟩
  rw [LinearMap.mem_ker] at hy ⊢
  rw [← Module.End.mul_apply, ← hcomm, Module.End.mul_apply, hy, map_zero]

theorem inertia_finite {x : LocalCorrespondence.LF} {n : ℕ} (V : LocalCorrespondence.WD x n) :
    (V.ρ '' ((((MonoidHom.snd _ (Multiplicative ℤ)).comp x.W.subtype).ker : Subgroup x.W) : Set x.W)).Finite := by
  set I := ((MonoidHom.snd _ (Multiplicative ℤ)).comp x.W.subtype).ker with hIdef
  obtain ⟨A, hA, hAU⟩ := isOpen_induced_iff.1 V.smooth
  have h1 : (1 : (x.Kb ≃ₐ[x.K] x.Kb) × Multiplicative ℤ) ∈ A := by
    have : (1 : x.W) ∈ Subtype.val ⁻¹' A := by rw [hAU]; exact map_one V.ρ
    simpa using this
  obtain ⟨A1, A2, hA1, hA2, h11, h12, hsub⟩ := isOpen_prod_iff.1 hA 1 1 h1
  obtain ⟨E, hE, hEA⟩ := (krullTopology_mem_nhds_one_iff _ _ A1).1 (hA1.mem_nhds h11)
  let R : I → (E →ₐ[x.K] x.Kb) := fun w => w.1.1.1.toAlgHom.comp E.val
  have hfac : Function.FactorsThrough (fun w : I => V.ρ w.1) R := by
    intro w w' hw
    have hfix : (w.1⁻¹ * w'.1).1.1 ∈ E.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro z hz
      have := (DFunLike.congr_fun hw ⟨z, hz⟩ : w.1.1.1 z = w'.1.1.1 z)
      simp [AlgEquiv.mul_apply, ← this]
    have hu : V.ρ (w.1⁻¹ * w'.1) = 1 := by
      have : (w.1⁻¹ * w'.1) ∈ Subtype.val ⁻¹' A := hsub ⟨hEA hfix, by
        have h : (w.1⁻¹ * w'.1).1.2 = 1 := (mul_mem (inv_mem w.2) w'.2 : w.1⁻¹ * w'.1 ∈ I)
        rw [h]; exact h12⟩
      rw [hAU] at this
      exact this
    calc V.ρ w.1 = V.ρ w.1 * V.ρ (w.1⁻¹ * w'.1) := by rw [hu, mul_one]
      _ = V.ρ w'.1 := by rw [← map_mul, mul_inv_cancel_left]
  refine (Set.finite_range (Function.extend R (fun w : I => V.ρ w.1) 1)).subset ?_
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨R ⟨w, hw⟩, hfac.extend_apply _ ⟨w, hw⟩⟩

end ArtinGaloisProofs.InertiaFiniteSemisimple
