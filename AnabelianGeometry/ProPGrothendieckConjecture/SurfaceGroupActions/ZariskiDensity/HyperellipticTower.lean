import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.Main

noncomputable section
namespace ProPGrothendieck.SurfaceZariskiDensity
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.SurfaceActionWeightCriterion Polynomial
open scoped Pointwise Matrix Classical
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p}
theorem actsOnSecondHomologyBy_cyclotomicCharacter_of_Ov (η : Nonempty (k →+* Qb p)) (T : BranchedGaloisCover k Y.Q) (hF : T.IsFreeOnPlacesWithGenus Y.g) {ζ : ℕ → k} (hζ : CurveSurfaceGroup.Eps p ζ) {σ : k ≃+* k} {τ κ} (ov : T.LiesOverWithActionFixing σ τ κ ∅) :
    NodalSurfaceGroup.ActsOnSecondHomologyBy p (tp Y.a) (tp Y.b) κ (cyclotomicCharacter k p σ : ℤ_[p]ˣ) := by
  obtain ⟨h1, h2, -⟩ := ov
  have : NeZero (p : k) := ⟨by exact_mod_cast (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨⟨R⟩, hR⟩ := rep_of p k Y.Q T
  obtain ⟨hg, hk⟩ := (hR R fun N hN _ => Y.pro ⟨N, hN⟩).2 _ hF
  replace hk := fun γ h => hk γ ((CurveSurfaceGroup.fixesMaxProPUnramifiedOutside_iff₂ ∅ γ).2 h)
  have hG : CurveSurfaceGroup.Grp p (∅ : Finset (Place k R.M)) R.π := ⟨R.cont, R.surj, fun γ =>
    ⟨(genus_eq_iff_ker_le_unramifiedKernel η ⟨R.iR, R.iD, R.iS, hg⟩ (presentation_of_isProPSurfaceGroup Y.sf) R.π R.cont R.surj hk).1 rfl γ, hk γ⟩⟩
  obtain ⟨Ψ, hΨ⟩ := exists_algebraicClosure_equiv_of_towerField_equiv R R τ
  obtain ⟨a, ha⟩ := exists_ringEquiv_restrict_of_range_stable R.j.toRingHom τ fun w => ((R.fix _).trans ⟨fun h d => τ.injective (by rw [h2, h]), fun h d => by
    obtain ⟨d, rfl⟩ := κ.surjective d
    rw [← h2, h]⟩).trans (R.fix w).symm
  replace ha : ∀ m, R.j (a m) = τ (R.j m) := ha
  refine actsOnSecondHomologyBy_of_semilinear (presentation_of_isProPSurfaceGroup Y.sf).1 R.π hG hζ
    σ _ (fun m => cyclotomicCharacter.spec p σ _ (hζ m).1.pow_eq_one) a Ψ (fun c => R.j.injective ?_) (fun z => ?_) _ fun γ γ' h => T.inj (RingEquiv.ext fun z => ?_)
  · show R.j _ = R.j _
    rw [ha, R.j.commutes, R.j.commutes, h1]
  · rw [← R.ovr, ← R.ovr, hΨ, ha]
  · obtain ⟨z, rfl⟩ := τ.surjective z
    apply R.ι.injective
    rw [← h2, R.eqv, ← hΨ, ← hΨ, h, R.eqv]
end ProPGrothendieck.SurfaceZariskiDensity
