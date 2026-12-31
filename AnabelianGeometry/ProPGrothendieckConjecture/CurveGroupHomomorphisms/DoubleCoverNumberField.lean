import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.LocalExample
import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.NonabelianProPQuotient

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
theorem sp_of_numberField (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharZero K] [FiniteDimensional ℚ K] : IsSubPadic p K := by
  let f : K →ₐ[ℚ] Qb p := IsAlgClosed.lift
  have := finiteDimensional_adjoin_range_algHom (B := ℚ_[p]) f
  exact ⟨adjoin ℚ_[p] (Set.range f), _, _, intermediateField_fg_of_finiteDimensional _, ⟨f.toRingHom.codRestrict _ fun x => subset_adjoin _ _ ⟨x, rfl⟩⟩⟩

end ProPGrothendieck
