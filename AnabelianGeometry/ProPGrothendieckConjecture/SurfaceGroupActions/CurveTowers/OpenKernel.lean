import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.EquivariantFixedFields
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.Fibres

noncomputable section
namespace ProPGrothendieck.TowerLevels₃
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck.L0 (Qb)
theorem level_map_eq_one_of_level_eq_one {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {J : Set Q} (l l' : ProPLevel p J) (c : Q →* Q) (hc : Continuous c) (hJ : ∀ x ∈ J, c x ∈ J) (hO : ∀ x ∈ l'.O, c x ∈ l.O)
    (u : l'.O.toSubgroup) (h : l'.q u = 1) : l.q ⟨c u, hO _ u.2⟩ = 1 :=
  l.ker.ge (klA ((c.comp l'.O.toSubgroup.subtype).codRestrict l.O.toSubgroup fun x => hO _ x.2) ((hc.comp continuous_subtype_val).subtype_mk _) (fun _ hx => hJ _ hx) (l'.ker.le h))
theorem exists_characteristic_openNormal_central_le {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (g : OpenImageReduction.IsTopologicallyFinitelyGenerated₃ (⊤ : Subgroup Q)) (z : ∀ d : Q, (∀ v, d * v = v * d) → d = 1)
    (O : OpenNormalSubgroup Q) : ∃ N : OpenNormalSubgroup Q, (∀ d, (∀ x, d * x * d⁻¹ * x⁻¹ ∈ N) → d ∈ O) ∧ N ≤ O ∧ ∀ c : MulAut Q, Continuous c → ∀ x ∈ N, c x ∈ N := by
  obtain ⟨C, c1, c2, c3⟩ := exists_antitone_characteristic_openNormal_basis g
  have : ∃ n, ∀ d, (∀ x, d * x * d⁻¹ * x⁻¹ ∈ C n) → d ∈ O := by
    by_contra! h
    have cl : ∀ n, IsClosed {d : Q | (∀ x, d * x * d⁻¹ * x⁻¹ ∈ C n) ∧ d ∉ O} := fun n => IsClosed.inter (s₁ := {d : Q | ∀ x, d * x * d⁻¹ * x⁻¹ ∈ C n})
      (by rw [Set.ofPred_forall]; exact isClosed_iInter fun x => (C n).isClosed.preimage (by fun_prop)) O.isOpen.isClosed_compl
    obtain ⟨d, hd⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun n => {d : Q | (∀ x, d * x * d⁻¹ * x⁻¹ ∈ C n) ∧ d ∉ O}) (fun n d a => ⟨fun x => c1 n.le_succ (a.1 x), a.2⟩) h (cl 0).isCompact cl
    replace hd := Set.mem_iInter.1 hd
    refine (hd 0).2 (z d (fun v => ?_) ▸ O.one_mem)
    by_contra n
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := d * v * d⁻¹ * v⁻¹)) fun e => n (by
      rwa [Set.mem_singleton_iff, eq_comm, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at e)
    obtain ⟨m, hm⟩ := c3 U.toOpenSubgroup
    exact hU (hm ((hd m).1 v)) rfl
  obtain ⟨n, h⟩ := this
  exact ⟨C n, h, fun d hd => h d fun x => show _ ∈ (C n).toOpenSubgroup by simpa [mul_assoc] using (C n).mul_mem hd ((C n).isNormal'.conj_mem _ ((C n).inv_mem hd) x), c2 n⟩
theorem exists_openSubgroup_inner_mod {Q E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (j : Q →* E) (κ : E →* MulAut Q)
    (kj : ∀ q, κ (j q) = MulAut.conj q) (kc : ∀ x, Continuous fun e => κ e x) (N : OpenNormalSubgroup Q) (kN : ∀ e, ∀ x ∈ N, κ e x ∈ N) (O : Subgroup Q) :
    ∃ R : OpenSubgroup E, ∀ e, e ∈ R ↔ ∃ o ∈ O, ∀ x, o * x * o⁻¹ * (κ e x)⁻¹ ∈ N := by
  let ρ : E →* Monoid.End (Q ⧸ N.toSubgroup) :=
    { toFun := fun e => QuotientGroup.map _ _ (κ e).toMonoidHom (kN e)
      map_one' := QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun x => congrArg QuotientGroup.mk (by simp))
      map_mul' := fun a b => QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun x => congrArg QuotientGroup.mk (by simp)) }
  refine ⟨⟨(O.map (ρ.toHomUnits.comp j)).comap ρ.toHomUnits, Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_⟩, fun e => exists_congr fun o => and_congr_right fun _ => ?_⟩
  · have : ∀ᶠ e in nhds (1 : E), ∀ q : Q ⧸ N.toSubgroup, (κ e q.out)⁻¹ * q.out ∈ N :=
      Filter.eventually_all.2 fun q => (N.isOpen.preimage ((kc _).inv.mul continuous_const)).mem_nhds (by simp)
    filter_upwards [this] with e he
    refine ⟨1, one_mem _, Units.ext ((congrArg Units.val (map_one _)).trans (MonoidHom.ext fun q => ?_))⟩
    rw [← q.out_eq]; exact (QuotientGroup.eq.2 (he q)).symm
  · rw [Units.ext_iff]
    have : ∀ x, ρ (j o) (x : Q) = ρ e x ↔ o * x * o⁻¹ * (κ e x)⁻¹ ∈ N := fun x => by
      rw [← MulAut.conj_apply, ← kj, ← div_eq_mul_inv]; exact QuotientGroup.eq_iff_div_mem
    exact ⟨fun h x => (this x).1 (DFunLike.congr_fun h _), fun h => QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun x => (this x).2 (h x))⟩
end ProPGrothendieck.TowerLevels₃
