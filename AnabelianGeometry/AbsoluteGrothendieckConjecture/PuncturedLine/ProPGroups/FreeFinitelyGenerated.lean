import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.InertiaKummerStatement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.ProPGenerators

namespace AbsoluteGrothendieck.PuncturedLineInertia.ProPGroups
open AbsoluteGrothendieck.SecondMomentDistributions
variable (p : ℕ) [Fact p.Prime]

theorem isLocallyConstant_of_open_le_ker {G P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group P] (f : G →* P)
    (K : Subgroup G) (hK : IsOpen (K : Set G)) (hf : ∀ k ∈ K, f k = 1) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨(fun w => x⁻¹ * w) ⁻¹' (K : Set G), hK.preimage (continuous_const.mul continuous_id), ?_,
    fun w hw => ?_⟩
  · show x⁻¹ * x ∈ K
    rw [inv_mul_cancel]
    exact K.one_mem
  · have := hf _ hw
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    exact this.symm

theorem isPGroup_multiplicative_zmod₇ : IsPGroup p (Multiplicative (ZMod p)) := IsPGroup.of_card (n := 1) (by
  rw [← Nat.card_congr (Multiplicative.ofAdd (α := ZMod p)), Nat.card_zmod, pow_one])

end AbsoluteGrothendieck.PuncturedLineInertia.ProPGroups
