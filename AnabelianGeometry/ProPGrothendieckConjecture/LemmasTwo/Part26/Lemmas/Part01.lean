import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Lemmas.Part02
import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part12
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.NumberFieldCase
import AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Part04
import AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Genus

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1
open Polynomial IntermediateField ProPGrothendieck.CurveTowers
open AbsoluteGrothendieck.L0 (Qb)
theorem Mc_empty_of_Mc_trivial {p : ℕ} {k Ω Q : Type} [Field k] [Field Ω] [Algebra k Ω] [Group Q] [TopologicalSpace Q] {M : IntermediateField k Ω} {C} {h : Ge M →* Q}
    (a : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p .univ {{1}} M C h) : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p .univ {{1}} M ∅ h := by
  have e : ∀ P, NuS M C P = NuS M ∅ P := fun P => le_antisymm (sInf_le_sInf fun U u => ⟨u.1, u.2.1, u.2.2.1, fun V v _ => u.2.2.2 V v id⟩)
    (sInf_le_sInf fun U u => ⟨u.1, u.2.1, u.2.2.1, fun V v _ s hs => Subgroup.mem_sInf.1 (a.2.2.2.1.le
      (Eq.le (a.2.2.2.2.2.ge ⟨V, v, rfl⟩) ⟨s, hs, rfl⟩)) U ⟨u.1, u.2.1, fun _ _ _ => trivial, u.2.2.2⟩⟩)
  exact ⟨⟨a.1.1, a.1.2.1, a.1.2.2.1, a.1.2.2.2.1, Set.finite_empty⟩, a.2.1, a.2.2.1, e _ ▸ a.2.2.2.1, e _ ▸ a.2.2.2.2.1, a.2.2.2.2.2⟩
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurveSurfaceGroup in
theorem mem_NuS_of_Mc_map_eq {p : ℕ} {k k' Ω F Q : Type} [Field k] [Field k'] [CharZero k'] [Field Ω] [Field F] [IsAlgClosed F] [Algebra k Ω] [Algebra k' F] [Group Q] [TopologicalSpace Q] [T2Space Q] {M : IntermediateField k Ω}
    {M' : IntermediateField k' F} {C C' 𝓘} {h : Ge M →* Q} {h' : Ge M' →* Q} (a : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p .univ 𝓘 M C h) (b : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p .univ 𝓘 M' C' h') {s s'} (e : h s = h' s') (m : s ∈ NuS M ∅ {p}) : s' ∈ NuS M' ∅ {p} := by
  have := b.1.2.2.2.1
  have := compactSpace_Ge M'
  refine Subgroup.mem_sInf.2 fun N hN => ?_
  have := hN.1
  have : DiscreteTopology (Ge M' ⧸ N) := QuotientGroup.discreteTopology hN.2.1
  obtain ⟨t, ht, o⟩ := as_lift h' (QuotientGroup.mk' N) b.2.1 b.2.2.1 QuotientGroup.continuous_mk fun δ e =>
    (QuotientGroup.eq_one_iff δ).2 (Subgroup.mem_sInf.1 (b.2.2.2.1.le e) N ⟨hN.1, hN.2.1, fun _ _ _ => trivial, fun V v _ => hN.2.2.2 V v id⟩)
  refine (QuotientGroup.eq_one_iff _).1 ((o s').symm.trans (e ▸ Subgroup.mem_sInf.1 m (t.comp h).ker ⟨inferInstance, (isOpen_discrete {1}).preimage (ht.comp a.2.1), fun q c d => hN.2.2.1 q c (d.trans ?_), fun V v _ u i => ?_⟩))
  · rw [Subgroup.index_ker]
    exact Subgroup.card_subgroup_dvd_card _
  obtain ⟨V', v', e⟩ := (a.2.2.2.2.2.symm.trans b.2.2.2.2.2).le ⟨V, v, rfl⟩
  obtain ⟨u', i', e'⟩ := e.le ⟨u, i, rfl⟩
  exact (congrArg t e'.symm).trans ((o u').trans ((QuotientGroup.eq_one_iff _).2 (hN.2.2.2 V' v' id u' i')))
end ProPGrothendieck.MotivicMarkedExtensions.T1
