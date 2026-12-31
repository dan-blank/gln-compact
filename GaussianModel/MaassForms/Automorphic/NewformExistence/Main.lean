import GaussianModel.MaassForms.Automorphic.NewformExistence.HarmonicFlow
import GaussianModel.MaassForms.Automorphic.NewformExistence.PrimeLevel
import GaussianModel.MaassForms.Automorphic.AdelicLift.Main
import GaussianModel.MaassForms.Automorphic.Decay.ConstantTerm

noncomputable section
namespace Maass.Automorphic.Exists
open Adelic Lift Statement UpperHalfPlane Module.End
open scoped MatrixGroups RealInnerProductSpace

theorem exists_joint {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type} (A : ι → E →L[ℝ] E) {V : Submodule ℝ E} [FiniteDimensional ℝ V] (z : V ≠ ⊥)
    (m : ∀ i, ∀ v ∈ V, A i v ∈ V) (s : ∀ i, ∀ v ∈ V, ∀ w ∈ V, ⟪A i v, w⟫ = ⟪v, A i w⟫) (c : ∀ i j, ∀ v ∈ V, A i (A j v) = A j (A i v)) :
    ∃ v ∈ V, v ≠ 0 ∧ ∀ i, ∃ c : ℝ, A i v = c • v := by
  have := Submodule.nontrivial_iff_ne_bot.2 z
  have h := LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute (T := fun i => (A i).toLinearMap.restrict (m i)) (fun i v w => s i v v.2 w w.2)
    fun i j _ => LinearMap.ext fun v => Subtype.ext (c i j v v.2)
  obtain ⟨χ, n⟩ := not_forall.1 (iSup_eq_bot.not.1 (h.trans_ne top_ne_bot))
  obtain ⟨v, a, b⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n
  exact ⟨v, v.2, by simpa, fun i => ⟨χ i, congrArg Subtype.val (mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 a i))⟩⟩

variable {ℓ : ℕ} [Fact ℓ.Prime] {v : H ℓ} {f : ℍ → ℝ} {p : ℕ} {k : ℝ → ℝ}

theorem padded_hecke {N} (q : p.Prime) (d : ¬p ∣ N) (f) : padded (heckeSum p f) = heckeAll N p (padded f) := funext fun z => by
  by_cases l : 0 < z.im
  · simpa [padded_coe _ ⟨z, l⟩, hecke_eq q d, q.ne_zero, heckeSum] using hecke_padded (N := N) (n := p) f ⟨z, l⟩
  · simp [heckeAll_prime q, fold, padded_apply, l, q.pos]

variable [Adelic.Decay ℓ]

theorem isCuspForm {c μ : ℝ} (h : Classic 1 v f) (t : Test k) (z : c ≠ 0) (a : smear k f = c • f) (b : smear (radial k) f = μ • f) : IsCuspForm ℓ (f ·) := by
  have n := one ℓ
  have x := h.smul c⁻¹
  have e : smear k (c⁻¹ • f) = f := by rw [smear_const_smul, a, inv_smul_smul₀ z]
  have w := smoothed_bounded_eigenfunction_of_weak n (μ := c⁻¹ * μ) t x (((x.classical_selberg_convolution n t.rad).1.eq_iff ((x.classical_selberg_convolution n t).1.smul _)).2 (by rw [e, smear_const_smul, b, smul_smul]))
  have o := over_shadow n t (c⁻¹ • v)
  rw [shadow_eq n t x.1 x.2] at o
  rw [e] at w o
  obtain ⟨C, l⟩ := w.3
  have i : Invariant ℓ f := by simpa using h.2
  refine ⟨w.2.1, ⟨_, w.2.2⟩, i.map _, fun γ => ⟨0, .of_bound C (.of_forall fun _ => by simpa using l _)⟩, fun γ z => ?_⟩
  have q (x : ℝ) : value (kern n k) (c⁻¹ • v) ((real z.toSL2R)⁻¹ * real (upper x) * (rat (intSLToRationalGL γ))⁻¹ : G ℓ) = f (γ • (-x +ᵥ z)) := by
    rw [o.eq_part n h.2 _ (mul_mem (mul_mem (inv_mem (real_mem _)) (real_mem _)) (inv_mem (int_mem_part n (mem_Gamma0.2 (one_dvd _)))))]
    simp only [mul_inv_rev, inv_inv, mul_smul, Lift.real_smul, toSL2R_smul_I, int_smul]
    congr 2; simp [inv_smul_eq_iff, upper_smul]
  have s := Decay.constant_eq_zero (smooth_kern n t) (c⁻¹ • v) (real z.toSL2R)⁻¹ (inv_mem ⟨intSLToRationalGL γ, rfl⟩) (T := -ℓ)
    fun x => by simpa only [q, neg_add, neg_neg] using periodic_cusp i γ z (-x)
  simp only [q] at s
  rw [intervalIntegral.integral_comp_neg fun x => f (γ • (x +ᵥ z)), intervalIntegral.integral_symm, neg_zero, neg_neg, neg_eq_zero] at s
  rw [intervalIntegral.integral_ofReal, s, Complex.ofReal_zero]

end Maass.Automorphic.Exists
