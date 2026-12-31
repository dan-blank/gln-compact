import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.Statements
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.LevelCurveFamily

noncomputable section
namespace ProPGrothendieck.ProSigmaFreeGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.ProSigmaSurfaceGroups (exists_surjective_restrict_mulAut fam_fix exists_lift_restrict_of_range_stable fam_pin)
variable {p : ℕ} [Fact p.Prime] {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Group Q] [TopologicalSpace Q]

variable [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]

variable (p) in
structure largestTowerOfLevel (T : BranchedGaloisCover k Q) (V : Subgroup Q) (n : ℕ) where
  F : Type
  [i1 : Group F]
  [i2 : TopologicalSpace F]
  [i3 : IsTopologicalGroup F]
  [i4 : CompactSpace F]
  [i5 : T2Space F]
  [i6 : TotallyDisconnectedSpace F]
  q : V →* F
  up : ProfiniteSurfaceGroupLocal.Up p V q
  fr : Fr p F n
  S : BranchedGaloisCover k F
  mx : FreeGroupTowers.Max S n
  j : S.KK →ₐ[k] T.KK
  hj : ∀ v z, j (S.af (q v) z) = T.af v (j z)
  st : ∀ σ τ κ B, T.LiesOverWithActionFixing σ τ κ B → (∀ d, κ d ∈ V ↔ d ∈ V) → ∀ y, τ y ∈ Set.range j ↔ y ∈ Set.range j
attribute [instance] largestTowerOfLevel.i1 largestTowerOfLevel.i2 largestTowerOfLevel.i3 largestTowerOfLevel.i4 largestTowerOfLevel.i5 largestTowerOfLevel.i6

end ProPGrothendieck.ProSigmaFreeGroups
