import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.OuterActionStatements
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.HyperbolicCurveStatements
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.RamifiedTowerDefs
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.OpenKernel
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.CyclotomicCharacter.InfiniteImage
import AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Steps.Part07
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.BadPlacesOverConstants

noncomputable section
namespace ProPGrothendieck.IR
open IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.TowerLevels₃
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
theorem exists_not_isOfFinOrder_cyclotomicCharacter_subPadic {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {F Ω : Type} [Field F] [Field Ω] [CharZero Ω] [Algebra F Ω] [IsAlgClosed Ω] [IsGalois F Ω] (hF : IsSubPadic p F) :
    ∃ s : Ω ≃ₐ[F] Ω, ¬ IsOfFinOrder (cyclotomicCharacter Ω p s.toRingEquiv) := by
  by_contra! h
  have : NeZero (p - 1) := ⟨(Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt).ne'⟩
  refine MarkedSurfaceGroups.infinite_range_cyclotomicCharacter_of_subPadic (Ω := Ω) hF (Set.Finite.subset (s := (rootsOfUnity (p - 1) ℤ_[p] : Set ℤ_[p]ˣ)) (inferInstance : Finite (rootsOfUnity (p - 1) ℤ_[p])) ?_)
  rintro _ ⟨s, rfl⟩
  obtain ⟨n, n0, hn⟩ := isOfFinOrder_iff_pow_eq_one.1 (h s)
  exact by_contra fun h' => (FinitelyGeneratedFields.ab p ℂ _ hp h').1 n n0.ne' hn
end ProPGrothendieck.IR
