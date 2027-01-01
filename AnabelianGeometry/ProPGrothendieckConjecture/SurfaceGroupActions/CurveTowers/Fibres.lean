import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Levels
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.GeometricQuotientTowers
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Embedding

noncomputable section
namespace ProPGrothendieck.TowerLevels₃
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck.L0 (Qb)
theorem exists_tower_placeStabilizers_eq (f0 : F0) {p : ℕ} [Fact p.Prime] {P : Set ℕ} {Q k κ : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] [Field k] [Field κ] [CharZero κ] [IsAlgClosed κ] [Algebra k κ]
    {𝓘 : Set (Set Q)} {R : (κ ≃ₐ[k] κ) → _} (hp : p ≠ 2) (hP : p ∈ P) (ι : Nonempty (κ →+* Qb p)) (h : SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p P 𝓘 R) : (CompactSpace Q ∧ TotallyDisconnectedSpace Q) ∧
    ∃ (k₀ : Type) (_ : Field k₀) (_ : CharZero k₀) (_ : IsAlgClosed k₀) (T : BranchedGaloisCover k₀ Q), Nonempty (k₀ →+* Qb p) ∧ TowerHasGroupType p P T ∧ 𝓘 = PlaceStabilizers k₀ T.af := by
  obtain ⟨Ω, _, _, _, M, C, θ, h, m, -⟩ := h
  have : CharZero k := (algebraMap k κ).charZero
  have : CharZero (algebraicClosure k Ω) := charZero_of_injective_algebraMap (algebraMap k _).injective
  have : IsAlgClosed (algebraicClosure k Ω) := IsAlgClosure.isAlgClosed k
  have i : Nonempty (algebraicClosure k Ω →+* Qb p) := ⟨ι.some.comp (IsAlgClosed.lift (R := k) (M := κ) (S := algebraicClosure k Ω)).toRingHom⟩
  obtain ⟨a, ⟨T, e, r⟩, -⟩ := ProSigmaSurfaceGroups.res_main k Ω M C m.1 P Q h m.2.1 m.2.2.1 m.2.2.2.1.ge
  exact ⟨⟨a.1, a.2.1⟩, _, _, _, _, T, i, (f0 p P k Ω Q M C h hp hP i m.1 m.2.1 m.2.2.1 m.2.2.2.1.ge T e r).1 𝓘 m⟩
end ProPGrothendieck.TowerLevels₃
