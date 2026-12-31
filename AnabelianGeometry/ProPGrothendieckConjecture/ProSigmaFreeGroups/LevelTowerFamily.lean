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

example (P : Set ℕ) (r : ℕ) (K : Type) [Field K] [Algebra K k] [Algebra.IsAlgebraic K k] :
    (∀ T : BranchedGaloisCover k Q, IsFreeProSigmaOfRank p P Q r ∧ IsSubPadic p K ∧ T.SmallAutomorphismsLiftToTowers p T K (fun _ _ => True) ∧ EveryFreeLevelHasCurve p r T →
      ∃ Z : OpenNormalSubgroup Q → Set T.KK, (∀ V V', V' ≤ V → Z V ⊆ Z V') ∧ (∀ V d, Set.MapsTo (T.af d) (Z V) (Z V)) ∧ ∀ V,
        ∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : IsTopologicalGroup F) (_ : CompactSpace F) (_ : T2Space F)
          (_ : TotallyDisconnectedSpace F) (U : BranchedGaloisCover k F) (θ : U.KK →ₐ[k] T.KK) (q : V.toSubgroup →* F), Z V = Set.range θ ∧
          (∀ v : V.toSubgroup, θ ∘ U.af (q v) = T.af v ∘ θ) ∧ ProfiniteSurfaceGroupLocal.Up p V.toSubgroup q ∧ FreeGroupTowers.Max U (V.toSubgroup.index * (r - 1) + 1)) ↔
    ProSigmaFreeGroups.ProSigmaFreeFamilyExists p P k Q r K := by
  refine ⟨fun H fq sp T st al => ?_, fun H T ⟨fq, sp, st, al⟩ => ?_⟩
  · obtain ⟨Z, a, b, c⟩ := H T ⟨fq, sp, st, al⟩
    choose F _ _ _ _ _ _ U θ q e hq up mx using c
    have m : ∀ V y, y ∈ (θ V).fieldRange ↔ y ∈ Z V := fun V y => by rw [e]; rfl
    exact ⟨fun V => (θ V).fieldRange, fun V' V le y hy => (m _ _).2 (a V V' le ((m _ _).1 hy)), fun V =>
      ⟨fun d z hz => (m _ _).2 (b V d ((m _ _).1 hz)), F V, _, _, inferInstance, inferInstance, inferInstance, inferInstance,
        q V, U V, θ V, up V, mx V, rfl, fun v z => congrFun (hq V v) z⟩⟩
  · obtain ⟨Z, a, b⟩ := H fq sp T st al
    refine ⟨fun V => Z V, fun V V' le => a le, fun V d z hz => (b V).1 d z hz, fun V => ?_⟩
    obtain ⟨F, _, _, _, _, _, _, q, U, θ, up, mx, e, hq⟩ := (b V).2
    exact ⟨F, _, _, ‹_›, ‹_›, ‹_›, ‹_›, U, θ, q, (congrArg SetLike.coe e).symm.trans θ.coe_fieldRange, fun v => funext (hq v), up, mx⟩

end ProPGrothendieck.ProSigmaFreeGroups
