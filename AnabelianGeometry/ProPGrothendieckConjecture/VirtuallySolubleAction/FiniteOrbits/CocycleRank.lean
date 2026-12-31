import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.DeckGroupFaithful
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FunctionRing
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.ValueSpan

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped MvPowerSeries.WithPiTopology Classical
section
variable {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {G : Subgroup (MulAut Q)} {U O W : Subgroup Q} {g : ℕ} {a b : Fin g → Q}
theorem th_ne (h : IsProPSurfaceGroup p a b) : HoldsOffThinSet fun ψ : Pt p Q => ψ ≠ 1 := by
  obtain ⟨l, cl, h1, -⟩ := FinitelyGeneratedFields.et_ex h (fun _ => 1) fun _ => 0
  let i : Fin g := ⟨0, by have := h.1; omega⟩
  have t : Filter.Tendsto ((p : ℤ_[p]) ^ ·) Filter.atTop (nhds 0) := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.1.one_lt))
  refine ⟨(fun ψ => ψ (a i)) - fun ψ => ψ 1, sub_mem (character_apply_mem_boundedFunctions _) (character_apply_mem_boundedFunctions _), ⟨(zC p).toMonoidHom.comp ((PadicInt.addChar_of_value_at_one _ t).toMonoidHom.comp l), trivial,
    ((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val).comp ((PadicInt.continuous_addChar_of_value_at_one t).comp (continuous_toAdd.comp cl)), ?_⟩, fun ψ _ _ n e => n (by simp [e])⟩
  simp [h1, hp.1.ne_zero]
theorem isPersistentOfRank_mul_relIndex {M : ∀ U : Subgroup Q, Fa p U} {m : ℕ} (h : IsPersistentOfRank G U M m) (l : O ≤ U) : IsPersistentOfRank G O M (m * O.relIndex U) :=
  ⟨⟨fun W w o k ⟨k', a, b⟩ => h.1.1 W (w.trans l) o k ⟨k', Subgroup.map_mono l a, b⟩, fun W w => h.1.2 W (w.trans l)⟩, fun W w o => by
    rw [mul_assoc, mul_comm (O.relIndex U), Subgroup.relIndex_mul_relIndex _ _ _ w l]; exact h.2 W (w.trans l) o⟩
theorem th_tt {M : Fa p W} (h : A2 G U M) : HoldsForSimpleQuotients G U M := ev_mono₃ h fun _ t => holdsOffThinSubset_mono t fun _ _ _ o S' => o S' _ le_rfl
variable [IsTopologicalGroup Q]
theorem th_a2 {M : Fa p O} (h : A2 G U M) (l : O ≤ U) (o : IsOpen (O : Set Q)) : A2 G O M := ev_mono₃ h fun N t => holdsOffThinSubset_mono t fun ψ _ _ r S' S s c => by
  obtain ⟨l₁, l₂, h1, h2, k⟩ := r S' S s c
  obtain ⟨m₁, g1, e1⟩ := exists_extension_of_additive_on_open o (fun y : O => l₁ y) (h1.1.comp continuous_subtype_val) fun s t => h1.2.2 _ (l s.2) _ (l t.2)
  obtain ⟨m₂, g2, e2⟩ := exists_extension_of_additive_on_open o (fun y : O => l₂ y) (h2.1.comp continuous_subtype_val) fun s t => h2.2.2 _ (l s.2) _ (l t.2)
  exact ⟨m₁, m₂, g1, g2, fun x y w => k x y (by rwa [show (x • l₁ + y • l₂) ∘ ((↑) : O → Q) = (x • m₁ + y • m₂) ∘ (↑) from funext fun z => by simp [e1, e2]])⟩
variable [CompactSpace Q] [TotallyDisconnectedSpace Q]
theorem exists_characteristic_le_of_proPSurfaceGroup (hQ : ProP p Q) (h : IsProPSurfaceGroup p a b) (O : OpenSubgroup Q) : ∃ N ≤ O.toSubgroup, IsOpenCharacteristicSubgroup N := by
  have := Subgroup.finiteIndex_of_finite_quotient (H := O.toSubgroup)
  have o := Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _ O.isClosed)
  have := QuotientGroup.discreteTopology o
  let H := {t : Q →* Q ⧸ O.toSubgroup.normalCore // IsLocallyConstant t}
  have : Finite H := Finite.of_injective (fun t : H => t.1 ∘ Sum.elim a b) fun t t' e => Subtype.ext (MonoidHom.ext
    (SurfaceGroupOuterActions.M.mk_dense hQ h (t.1.eqLocus t'.1) (isClosed_eq t.2.continuous t'.2.continuous) (congrFun e)))
  exact ⟨⨅ t : H, t.1.ker, fun u m => Subgroup.normalCore_le _ ((QuotientGroup.eq_one_iff u).1
    (Subgroup.mem_iInf.1 m ⟨QuotientGroup.mk' _, (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk⟩)),
    by rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun q => q.2 {1}, fun κ c u m => Subgroup.mem_iInf.2 fun t => Subgroup.mem_iInf.1 m ⟨t.1.comp κ.toMonoidHom, t.2.comp_continuous c⟩⟩
variable [T2Space Q]
theorem th_rk (p2 : p ≠ 2) (hQ : ProP p Q) (sf : IsProPSurfaceGroup p a b) {h : ℕ} {x : Fin h ⊕ Fin h → O} {χ : O →* SurfacePowerSeriesRing p h} (u : IsUniversalSurfaceCharacter x χ) :
    HoldsOffThinSet fun ψ : Pt p O => Module.finrank ℂ_[p] (ContinuousTwistedCocycles ψ) = 2 * (g - 1) * O.index + 1 := holdsOffThinSubset_mono (th_ne u.2.1) fun ψ _ c n => by
  let Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p := { Q := Q, g := g, a := a, b := b, odd := p2, pro := exists_index_openSubgroup_eq_pow_of_proP Fact.out hQ, sf := sf }
  have e : h = O.index * (g - 1) + 1 := ((SurfaceActionWeightCriterion.systemsCocyclesSecondHomology_holds p Y O).2 h (fun i => x i) ⟨u.1, x, fun _ => rfl, u.2.1⟩).1
  obtain ⟨E, k⟩ := exists_evaluation_universalCharacter (ub_of_uv hQ u)
  have e' : (E ψ).toMonoidHom.comp χ = ψ := MonoidHom.ext (k ψ c).2
  have r := (cocycles_eq_g3Z_and_finrank p2 hQ u (k ψ c).1 (by rwa [e'])).2
  rw [e'] at r
  rw [r, mul_assoc, mul_comm (g - 1)]
  omega
end
end ProPGrothendieck.VirtuallySolubleAction
