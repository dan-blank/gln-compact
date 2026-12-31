import AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.TransferStatements
import ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.RestrictedRamification
open NumberField MulAction Multiplicative ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise
open Filter Topology
theorem continuous_algEquiv_of_eventually_eq₂ {T A B : Type} [TopologicalSpace T] [Field A] [Field B] [Algebra A B] (φ : T → (B ≃ₐ[A] B))
    (H : ∀ t z, ∀ᶠ s in 𝓝 t, φ s z = φ t z) : Continuous φ := by
  rw [continuous_iff_continuousAt]
  intro t
  have key : Tendsto (fun s => (φ t)⁻¹ * φ s) (𝓝 t) (𝓝 1) := by
    intro U hU
    obtain ⟨N, hN, sub⟩ := (krullTopology_mem_nhds_one_iff A B U).1 hU
    let b := Module.finBasis A N
    have : ∀ᶠ s in 𝓝 t, ∀ i, φ s (b i) = φ t (b i) := eventually_all.2 fun i => H t _
    refine mem_map.2 (this.mono fun s hs => sub ?_)
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    have e : (φ s).toLinearMap ∘ₗ N.val.toLinearMap = (φ t).toLinearMap ∘ₗ N.val.toLinearMap := b.ext hs
    have e' : φ s y = φ t y := LinearMap.congr_fun e ⟨y, hy⟩
    simp [e']
  have := key.const_mul (φ t)
  simpa [ContinuousAt] using this

theorem eventually_algEquiv_apply_eq₃ {A B : Type} [Field A] [Field B] [Algebra A B] [Algebra.IsAlgebraic A B] (t : B ≃ₐ[A] B) (z : B) :
    ∀ᶠ s in 𝓝 t, s z = t z := by
  have o := stabilizer_isOpen_of_isIntegral (K := A) z
  have c : Continuous fun s : B ≃ₐ[A] B => t⁻¹ * s := continuous_const_mul _
  have : ∀ᶠ s in 𝓝 t, t⁻¹ * s ∈ MulAction.stabilizer (B ≃ₐ[A] B) z :=
    (o.preimage c).mem_nhds (by simp)
  refine this.mono fun s hs => ?_
  have : t⁻¹ (s z) = z := hs
  exact t.symm_apply_eq.1 this
end ProPGrothendieck.RestrictedRamification
