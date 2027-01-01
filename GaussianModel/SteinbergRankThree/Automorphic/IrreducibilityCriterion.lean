import GaussianModel.SteinbergRankThree.Automorphic.CompactImage.Equidistribution
import GaussianModel.SteinbergRankThree.Automorphic.CompactImage.MeanSquareConcentration
import GaussianModel.SteinbergRankThree.Automorphic.CompactImage.ExtremeEigenspaces

namespace SteinbergRankThree.Analysis.More

open Matrix ComplexConjugate Image
open scoped ComplexOrder

variable {F G : Type} [Field F] [NumberField F] [Group G] [TopologicalSpace G] {d : ℕ} (σ : G →ₜ* unitaryGroup (Fin d) ℂ)

theorem isChar_projection {P : Matrix (Fin d) (Fin d) ℂ} (p : IsStarProjection P) (k : ∀ g, Commute P (σ g).1) (ne : P ≠ 0) :
    ∃ (n : ℕ) (_ : NeZero n), IsChar n fun g => (P * (σ g).1).trace := by
  have s : P.IsHermitian := p.isSelfAdjoint
  obtain ⟨f, c, e⟩ := trace_hermitian ((Submonoid.subtype _).comp σ.1) (continuous_subtype_val.comp σ.2) (fun g => (σ g).2) s k
  obtain ⟨n, c⟩ : ∃ n, IsChar n (∑ r ∈ Finset.univ.image s.eigenvalues, fun g => r * f r g) := by
    refine Finset.sum_induction _ (∃ n, IsChar n ·) (fun _ _ ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.add b⟩) ⟨0, (Automorphic.isChar_const 0).of_eq rfl (by simp)⟩
      (Finset.forall_mem_image.2 fun i _ => ?_)
    obtain e | (e : _ = _) := p.isIdempotentElem.spectrum_subset ℝ (s.eigenvalues_mem_spectrum_real i)
    exacts [⟨0, (Automorphic.isChar_const 0).of_eq rfl (by simp [e])⟩, by simpa [e] using c 1]
  replace c : IsChar n fun g => (P * (σ g).1).trace := c.of_eq rfl fun g => (Finset.sum_apply ..).trans (e g).symm
  refine ⟨n, ⟨fun z => ne (trace_conjTranspose_mul_self_eq_zero_iff.1 ?_)⟩, c⟩
  simpa [s.eq, p.isIdempotentElem.eq, z] using c.map_one

variable [MeasurableSpace G] [OpensMeasurableSpace G] (W : Weil F G) (one : HasMean (fun v => ‖(σ (W.Fr v)).1.trace‖ ^ 2) 1)
include one

end SteinbergRankThree.Analysis.More
