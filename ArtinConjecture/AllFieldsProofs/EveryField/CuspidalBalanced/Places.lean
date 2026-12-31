import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.UnramifiedFrobeniusCharpoly.B
open NumberField

theorem exists_j (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [IsDomain O] [CharZero O] [Algebra ℤ_[p] O]
    [Module.Finite ℤ_[p] O] : ∃ j : O →+* PadicAlgCl p,
      (∀ x : ℤ_[p], j (algebraMap ℤ_[p] O x) = algebraMap ℚ_[p] (PadicAlgCl p) (x : ℚ_[p])) ∧ Function.Injective j := by
  let _ : Algebra ℤ_[p] (PadicAlgCl p) := ((algebraMap ℚ_[p] (PadicAlgCl p)).comp PadicInt.Coe.ringHom).toAlgebra
  have hM : Function.Injective (algebraMap ℤ_[p] (PadicAlgCl p)) :=
    (algebraMap ℚ_[p] (PadicAlgCl p)).injective.comp ((Subtype.coind_injective_iff Subtype.property).mp fun ⦃a₁ a₂⦄ a => a)
  have hO : Function.Injective (algebraMap ℤ_[p] O) := by
    rw [RingHom.injective_iff_ker_eq_bot]
    by_contra hne
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    rw [RingHom.mem_ker] at hx
    have hu := PadicInt.unitCoeff_spec hx0
    rw [hu, map_mul, map_pow] at hx
    rcases mul_eq_zero.1 hx with h | h
    · exact (Units.map (algebraMap ℤ_[p] O).toMonoidHom (PadicInt.unitCoeff hx0)).ne_zero h
    · have h2 := pow_eq_zero_iff'.1 h
      rw [map_natCast] at h2
      exact (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) h2.1
  have : Module.IsTorsionFree ℤ_[p] O := Module.isTorsionFree_iff_algebraMap_injective.mpr hO
  have : Module.IsTorsionFree ℤ_[p] (PadicAlgCl p) := Module.isTorsionFree_iff_algebraMap_injective.mpr hM
  let f : O →ₐ[ℤ_[p]] PadicAlgCl p := IsAlgClosed.lift
  refine ⟨f.toRingHom, fun x => f.commutes x, ?_⟩
  rw [RingHom.injective_iff_ker_eq_bot]
  apply Ideal.eq_bot_of_comap_eq_bot (R := ℤ_[p])
  rw [eq_bot_iff]
  intro x hx
  rw [Ideal.mem_comap, RingHom.mem_ker] at hx
  have : algebraMap ℤ_[p] (PadicAlgCl p) x = 0 := by rw [← f.commutes x]; exact hx
  rw [Ideal.mem_bot]
  exact hM (this.trans (map_zero _).symm)

end ArtinAllFieldsProofs.UnramifiedFrobeniusCharpoly.B
