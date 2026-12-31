import ForMathlib.Compatibility02.Lemmas

open Filter Topology

variable {A κ : Type} {f : A → κ → ℂ} {x x' y y' z : κ → ℂ}

def Proportional (x y : κ → ℂ) : Prop := ∃ s : ℂ, s ≠ 0 ∧ y = s • x

protected theorem Proportional.rfl : Proportional x x := ⟨1, one_ne_zero, (one_smul ℂ x).symm⟩

theorem Proportional.symm (h : Proportional x y) : Proportional y x := by
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨s⁻¹, inv_ne_zero hs, (inv_smul_smul₀ hs x).symm⟩

theorem Proportional.map (h : Proportional x y) (τ : ℂ ≃+* ℂ) : Proportional (τ ∘ x) (τ ∘ y) := by
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨τ s, by simpa using hs, funext fun i => by simp⟩
