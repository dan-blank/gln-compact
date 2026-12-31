import GaussianModel.Cohomology.Weil.Statement

namespace GaussianCohomology.Weil

open MvPolynomial

variable {k ι : Type} [Field k] {n : ℕ}

theorem smoothEquations_space : SmoothEquations (∅ : Set (MvPolynomial ι k)) 0 := ⟨by simp, fun _ _ _ => ⟨Fin.elim0, by simp⟩⟩

theorem smoothEquations_hypersurface {f : MvPolynomial ι k} (h : f.IsHomogeneous n)
    (s : ∀ x : ι → AlgebraicClosure k, aeval x f = 0 → (∀ j, aeval x (pderiv j f) = 0) → x = 0) : SmoothEquations {f} 1 :=
  ⟨by simpa using ⟨n, h⟩, fun x ne z => ⟨fun _ => f, by simp, linearIndependent_unique_iff.2 fun e => ne (s x (z f rfl) (congrFun e)),
    fun g m => ⟨1, by simp [Set.mem_singleton_iff.1 m]⟩⟩⟩

end GaussianCohomology.Weil
