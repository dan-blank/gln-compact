import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.OpenMaps.ProPKernelStatements
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.OrbitOfCusps
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceAndFreeGroups.FreeProPGroups
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Main.CompleteCurve

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers.K
open Filter AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurveSurfaceGroup ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves IntermediateField
open scoped Topology Pointwise
theorem exists_noncommutative_pGroup_quotient {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {g n : ℕ} {a b : Fin g → E} {x : Fin n → E}
    (h : ProfiniteSurfaceGroupLocal.PreAll a b x) (l : 3 ≤ 2 * g + n) (q : ℕ) [Fact q.Prime] :
    ∃ (P : Type) (_ : Group P) (_ : Finite P) (t : E →* P), IsPGroup q P ∧ IsLocallyConstant t ∧ ∃ u v, t u * t v ≠ t v * t u := by
  obtain ⟨P, _, _, c, y, z, o⟩ := HigherDimensionalSources.exists_noncommutative_pGroup q
  rcases Nat.eq_zero_or_pos n with rfl | k
  · obtain ⟨t, ⟨t1, t2, -⟩, -⟩ := h.2 P (fun i => if (i : ℕ) = 0 then y else z) 1 1 (by simp [CuspedSurfaceGroupWeights.rel])
    exact ⟨P, inferInstance, inferInstance, t, c, t1, a ⟨0, by omega⟩, a ⟨1, by omega⟩, by simpa [t2] using o⟩
  · obtain ⟨e, he⟩ := ProfiniteSurfaceGroupLocal.profiniteSurfaceGroupLocal_Fr E _ _ a b x k h
    obtain ⟨t, ⟨t1, t2⟩, -⟩ := he P (fun i => if (i : ℕ) = 0 then y else z)
    exact ⟨P, inferInstance, inferInstance, t, c, t1, e ⟨0, by omega⟩, e ⟨1, by omega⟩, by simpa [t2] using o⟩
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
theorem Hy_of_commutator_not_mem (A : CurveWithCusps X) {H : Subgroup X.Au} (o : A.IsCoveringGroup H) (r : (H.subgroupOf A.J).Normal) {a b : X.Au} (a1 : a ∈ A.J) (b1 : b ∈ A.J) (n : a * b * a⁻¹ * b⁻¹ ∉ H) : A.IsHyperbolic₂ := by
  classical
  obtain ⟨M, g, gn, j⟩ := exists_intermediateField_genus_group_eq_fixing A
  have := isAlgebraic_of_gn gn
  obtain ⟨S, hS⟩ := exists_isCuspSet j
  obtain ⟨_, _, _, rfl⟩ := gn
  have := isGalois_of_isAlgebraic_ambient (L := M)
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap (Qb p) M).injective
  have : IsAlgClosure M X.Ω := ⟨inferInstance, inferInstance⟩
  obtain ⟨E, _, _, _, _, _, _, ρ, hc, hs, hk⟩ := CurveFundamentalGroupGenerators.fundamentalGroupExists_holds (Qb p) M X.Ω S
  let e := IsAlgClosure.equiv M (AlgebraicClosure M) X.Ω
  obtain ⟨α, β, x, -, hE, -⟩ := CurveGroupType.curveGroup_typeTheorem_holds (Qb p) M E _ _ S (ρ.comp (AlgEquiv.autCongr e).toMonoidHom) (CurveFundamentalGroupGenerators.padicAlgClCardContinuum_holds p).le (lists_equivFin_places S)
    ⟨hc.comp (continuous_autCongr₂ e), hs.comp (AlgEquiv.autCongr e).surjective, fun γ => (hk _).trans ⟨fun h => by
      have h2 := inAll_autCongr e.symm h
      rw [← AlgEquiv.autCongr_symm] at h2
      exact (AlgEquiv.autCongr e).symm_apply_apply γ ▸ h2, inAll_autCongr e⟩⟩
  have rg := (fixingAutInclusion_range M).trans j.symm
  have mJ γ : fixingAutInclusion M γ ∈ A.J := rg.le ⟨γ, rfl⟩
  have l : 3 ≤ 2 * FunctionFieldAdelesRiemannRoch.gen (Qb p) M + S.card := by_contra fun l => by
    obtain ⟨a, rfl⟩ := rg.ge a1
    obtain ⟨b, rfl⟩ := rg.ge b1
    obtain ⟨u, v⟩ := isOpen_comap_fixingAutInclusion j hS o
    replace v := Subgroup.comap_map_eq_self (f := ρ) (H := H.comap (fixingAutInclusion M)) fun γ h => v γ ((hk γ).1 h)
    replace u : IsOpen ((H.comap (fixingAutInclusion M)).map ρ : Set E) := (hc.isClosedMap.isQuotientMap hc hs).isOpen_preimage.1 (by rw [← Subgroup.coe_comap, v]; exact u)
    have : (H.comap (fixingAutInclusion M)).Normal := ⟨fun s m γ => by simpa using (show _ ∈ H from r.conj_mem ⟨_, mJ s⟩ m ⟨_, mJ γ⟩)⟩
    have := this.map ρ hs
    have := Subgroup.quotient_finite_of_isOpen _ u
    have := QuotientGroup.discreteTopology u
    suffices a * b * a⁻¹ * b⁻¹ ∈ H.comap (fixingAutInclusion M) from n (by simpa using this)
    refine v.le (Subgroup.mem_comap.2 ((QuotientGroup.eq_one_iff _).1 ?_))
    simp only [map_mul, map_inv, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_iff_eq_mul, one_mul]
    exact ev_ab hE (by omega) (QuotientGroup.mk' _) ((IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk) (ρ a) (ρ b)
  intro q hq
  have := Fact.mk hq
  obtain ⟨P, _, _, t, c, t1, u, v, w⟩ := exists_noncommutative_pGroup_quotient hE l q
  obtain ⟨u, rfl⟩ := hs u
  obtain ⟨v, rfl⟩ := hs v
  have m := fun s => Subgroup.mem_map_iff_mem (K := t.ker.comap ρ) (x := s) (fixingAutInclusion_injective M)
  refine ⟨(t.ker.comap ρ).map (fixingAutInclusion M), op_map_fixingAutInclusion_of_isOpen j hS (N := t.ker.comap ρ) ((t1.isOpen_fiber 1).preimage hc) fun b O δ n i => ?_, ⟨fun s k γ => ?_⟩, ?_, _, mJ u, _, mJ v, fun k => w ?_⟩
  · rw [Subgroup.mem_comap, (hk δ).2 fun N _ _ h => h b O δ n i]
    exact one_mem _
  · obtain ⟨s', k1, k2⟩ := k
    obtain ⟨γ', k3⟩ := rg.ge γ.2
    exact ⟨γ' * s' * γ'⁻¹, (inferInstance : (t.ker.comap ρ).Normal).conj_mem s' k1 γ', by rw [map_mul, map_mul, map_inv, k2, k3]; rfl⟩
  · rw [← rg, MonoidHom.range_eq_map, Subgroup.relIndex_map_map_of_injective _ _ (fixingAutInclusion_injective M), Subgroup.relIndex_top_right, Subgroup.index_comap_of_surjective _ hs, Subgroup.index_ker]
    exact (c.to_subgroup t.range).exists_card_eq
  · have : t (ρ (u * v * u⁻¹ * v⁻¹)) = 1 := (m _).1 (by simpa using k)
    simpa [mul_inv_eq_iff_eq_mul] using this
variable {Q : Type} [Group Q] [TopologicalSpace Q]
end ProPGrothendieck.CurvesOverTowers.K
