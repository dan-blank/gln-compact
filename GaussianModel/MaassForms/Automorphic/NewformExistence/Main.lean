import GaussianModel.MaassForms.Automorphic.AdelicLift.SelbergKernel
import GaussianModel.MaassForms.Automorphic.SpectralGap.PoincareSeries
import GaussianModel.MaassForms.Automorphic.NewformExistence.HeckeCommutativity
import GaussianModel.MaassForms.Automorphic.AdelicLift.Newform
import GaussianModel.MaassForms.Automorphic.LSeries.Whittaker
import GaussianModel.MaassForms.Automorphic.LSeries.Eigenvalues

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

end Maass.Automorphic.Exists
