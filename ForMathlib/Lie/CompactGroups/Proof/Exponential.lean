import ForMathlib.Lie.CompactGroups.Proof.Basic

open NormedSpace Filter Topology
open scoped Matrix

namespace Science.CompactGroups

open QuantumControl

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "⟪" X ", " Y "⟫" => traceInner X Y

section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]

theorem eventually_exists_exp_eq {G : Submonoid A} (closed : IsClosed (G : Set A)) (inv : ∀ g ∈ G, Ring.inverse g ∈ G)
    {U : Set A} (hU : U ∈ 𝓝 0) : ∀ᶠ g in 𝓝 1, g ∈ G → ∃ X ∈ lieAlgebraOf G, X ∈ U ∧ exp X = g := by
  have := FiniteDimensional.complete ℝ A
  let _ : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  obtain ⟨𝔤, h𝔤⟩ := exists_lieSubalgebra closed inv
  obtain ⟨C, hC⟩ := 𝔤.toSubmodule.exists_isCompl
  have := FiniteDimensional.complete ℝ (𝔤.toSubmodule × C)
  have d := ((hasStrictFDerivAt_exp.comp (0 : 𝔤.toSubmodule × C)
    (𝔤.toSubmodule.subtypeL ∘L .fst ℝ _ C).hasStrictFDerivAt).mul' (hasStrictFDerivAt_exp.comp (0 : 𝔤.toSubmodule × C)
      (C.subtypeL ∘L .snd ℝ _ C).hasStrictFDerivAt)).map_nhds_eq_of_surj (LinearMap.range_eq_top.2 fun x => by
        obtain ⟨p, rfl⟩ := (Submodule.prodEquivOfIsCompl _ _ hC).surjective x
        exact ⟨p, by simp [add_comm]⟩)
  simp only [Pi.mul_apply, map_zero, exp_zero, mul_one] at d
  rw [← d, eventually_map]
  filter_upwards [((continuous_subtype_val.comp continuous_fst).tendsto' 0 0 rfl).eventually hU,
    (continuous_snd.tendsto' 0 0 rfl).eventually (eventually_eq_zero (fun _ h _ => closed.closure_subset h) inv (D := C)
      fun Y hY h => Submodule.disjoint_def.1 hC.disjoint Y (h𝔤.ge h) hY)] with p h₁ h₂ h₃
  have := mul_mem (inv _ (h𝔤.le p.1.2 1)) (show exp p.1.1 * exp p.2.1 ∈ G from h₃)
  rw [one_smul, Ring.inverse_mul_cancel_left _ _ (by exact isUnit_exp _)] at this
  exact ⟨p.1, h𝔤.le p.1.2, h₁, by simp [h₂ this]⟩

end

variable {n : Type*} [Fintype n] [DecidableEq n]

variable {G : Submonoid (Matrix n n ℝ)} (compact : IsCompact (G : Set (Matrix n n ℝ)))
  (orth : G ≤ Matrix.orthogonalGroup n ℝ)

include compact orth

end Science.CompactGroups
