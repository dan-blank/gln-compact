import ArtinConjecture.GaloisFields.LFunctions.Doubling.SubspaceDeterminants
set_option autoImplicit false
open Matrix LocalCorrespondence LocalCorrespondence.LF
noncomputable section
namespace ArtinGaloisProofs.SubspaceDeterminants
variable {x : LocalCorrespondence.LF} {n : ℕ}

lemma deg_mul (a b : x.W) : deg (a * b) = deg a + deg b := by simp [deg]
lemma deg_inv (a : x.W) : deg a⁻¹ = -deg a := by simp [deg]

lemma mem_inv {V : WD x n} {a : Fin n → ℂ} : a ∈ V.inv ↔ ∀ w : x.W, deg w = 0 → V.ρ w *ᵥ a = a := by
  simp [WD.inv, Submodule.mem_iInf, sub_eq_zero]

lemma inv_stab (V : WD x n) (u : x.W) : Stab (V.ρ u) V.inv := fun a ha => by
  rw [mem_inv] at ha ⊢
  intro w hw
  have h0 : deg (u⁻¹ * w * u) = 0 := by rw [deg_mul, deg_mul, deg_inv, hw]; ring
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← map_mul, show w * u = u * (u⁻¹ * w * u) by group, map_mul,
    ← Matrix.mulVec_mulVec, ha _ h0]

lemma nrm_ne (s : ℂ) (w : x.W) : nrm s w ≠ 0 := by
  have q0 : (x.q : ℂ) ≠ 0 := by
    have : x.q ≠ 0 := fun e => x.v.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
    exact_mod_cast this
  simp [nrm, Complex.cpow_eq_zero_iff, q0]

lemma inertiaMonodromyInvariants_stable (V : WD x n) (u : x.W) : Stab (V.ρ u) V.inertiaInvariantsKerMonodromy := fun a ha => ⟨inv_stab V u a ha.1, by
  have h0 : V.N *ᵥ a = 0 := ha.2
  have h := congrArg (· *ᵥ a) (V.rel u)
  simp only [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, h0, Matrix.mulVec_zero] at h
  show V.N *ᵥ (V.ρ u *ᵥ a) = 0
  exact (smul_eq_zero.1 h.symm).resolve_left (nrm_ne 1 u)⟩

end ArtinGaloisProofs.SubspaceDeterminants
