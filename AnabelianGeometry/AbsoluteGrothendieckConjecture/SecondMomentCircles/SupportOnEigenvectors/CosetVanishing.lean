import AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.FromPresentations
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statements.PrincipalUnits

namespace AbsoluteGrothendieck.SecondMomentDistributions.MM
open AbsoluteGrothendieck.SecondMomentDistributions
open scoped Pointwise
noncomputable section

variable (p : ℕ) [Fact p.Prime]

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

theorem keeps_pow_of_keeps {V : Subgroup F} {T : MulAut F} (h : Keeps T V) (m : ℕ) :
    Keeps (T ^ m) V := by
  induction m with
  | zero => intro x; simp
  | succ m ih => intro x; rw [pow_succ, MulAut.mul_apply, ih, h]

theorem isHom_mono₂ {V V' : Subgroup F} {lam : F → ℤ_[p]} (h : IsHom p V lam)
    (hVV : V' ≤ V) : IsHom p V' lam :=
  ⟨h.1.mono fun _ hx => hVV hx, fun x hx y hy => h.2 x (hVV hx) y (hVV hy)⟩

end Group

section Group
variable {F : Type} [Group F] [TopologicalSpace F]

theorem levelSubgroup_anti {V : Subgroup F} {a n : ℕ} (han : a ≤ n) : NN p n V ⊆ NN p a V := by
  intro y hy
  refine ⟨hy.1, fun lam hlam => (hy.2 lam hlam).trans ?_⟩
  apply zpow_le_zpow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  simpa using han

theorem exists_isOpen_subgroup_eq_levelSubgroup [IsTopologicalGroup F] {W : Subgroup F} (hW : IsOpen (W : Set F))
    (hAb : HasAbelianisationCoordinates p W) (n : ℕ) : ∃ K : Subgroup F, (K : Set F) = NN p n W ∧ IsOpen (K : Set F) := by
  obtain ⟨⟨h, π, hπ, -, hrep⟩, -⟩ := hAb
  set r : ℝ := (p : ℝ) ^ (-(n : ℤ)) with hr
  have hr0 : 0 < r := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  let K : Subgroup F :=
    { carrier := {y | y ∈ W ∧ ∀ i, ‖π i y‖ ≤ r}
      one_mem' := ⟨W.one_mem, fun i => by rw [isHom_map_one₂ p (hπ i), norm_zero]; exact hr0.le⟩
      mul_mem' := fun {x y} hx hy => ⟨W.mul_mem hx.1 hy.1, fun i => by
        rw [(hπ i).2 x hx.1 y hy.1]
        exact (PadicInt.nonarchimedean _ _).trans (max_le (hx.2 i) (hy.2 i))⟩
      inv_mem' := fun {x} hx => ⟨W.inv_mem hx.1, fun i => by
        rw [isHom_map_inv₃ p (hπ i) hx.1, norm_neg]; exact hx.2 i⟩ }
  have hKN : (K : Set F) = NN p n W := by
    ext y
    constructor
    · rintro ⟨hy, hyi⟩
      refine ⟨hy, fun lam hlam => ?_⟩
      obtain ⟨c, hc⟩ := hrep lam hlam
      rw [hc y hy]
      refine padicInt_norm_sum_le p _ _ hr0.le fun i _ => ?_
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans (hyi i)
    · rintro ⟨hy, hyl⟩
      exact ⟨hy, fun i => hyl _ (hπ i)⟩
  refine ⟨K, hKN, ?_⟩
  apply Subgroup.isOpen_of_mem_nhds K (g := 1)
  have hV1 : (W : Set F) ∈ nhds (1 : F) := hW.mem_nhds W.one_mem
  have hev : ∀ᶠ y in nhds (1 : F), y ∈ W ∧ ∀ i, ‖π i y‖ ≤ r := by
    refine (Filter.eventually_mem_set.mpr hV1).and (Filter.eventually_all.mpr fun i => ?_)
    have hca : ContinuousAt (π i) 1 := (hπ i).1.continuousAt hV1
    have h0 : π i 1 = 0 := isHom_map_one₂ p (hπ i)
    have hball : Metric.closedBall (π i 1) r ∈ nhds (π i 1) := Metric.closedBall_mem_nhds _ hr0
    filter_upwards [hca.preimage_mem_nhds hball] with y hy
    rw [Set.mem_preimage, Metric.mem_closedBall, h0, dist_zero_right] at hy
    exact hy
  filter_upwards [hev] with y hy
  exact hy

theorem dist_eq_zero_of_coset_indicators [IsTopologicalGroup F] [CompactSpace F] (Q : Dist p F) (K : Subgroup F)
    (hK : IsOpen (K : Set F)) (g : LocallyConstant F ℂ_[p]) (hg : ∀ x, ∀ k ∈ K, g (x * k) = g x)
    (h : ∀ z, g z ≠ 0 → ∀ f : LocallyConstant F ℂ_[p], IsInd p f {x | z⁻¹ * x ∈ K} → Q f = 0) :
    Q g = 0 := by
  classical
  have : Finite (F ⧸ K) := Subgroup.quotient_finite_of_isOpen K hK
  have := Fintype.ofFinite (F ⧸ K)
  have hKc : IsClopen (K : Set F) := ⟨K.isClosed_of_isOpen hK, hK⟩
  have hcl : ∀ a : F, IsClopen {x | a⁻¹ * x ∈ K} := fun a =>
    hKc.preimage (continuous_const.mul continuous_id)
  let ind : F ⧸ K → LocallyConstant F ℂ_[p] := fun q =>
    LocallyConstant.charFn ℂ_[p] (hcl (Quotient.out q))
  have hind : ∀ q x, ind q x = if (QuotientGroup.mk x : F ⧸ K) = q then 1 else 0 := by
    intro q x
    simp only [ind, LocallyConstant.coe_charFn, Set.indicator_apply, Set.mem_setOf_eq,
      Pi.one_apply]
    congr 1
    apply propext
    rw [← QuotientGroup.eq, QuotientGroup.out_eq']
    exact eq_comm
  have hdec : g = ∑ q, g (Quotient.out q) • ind q := by
    apply LocallyConstant.coe_injective
    have := map_sum (LocallyConstant.coeFnAddMonoidHom (X := F) (Y := ℂ_[p]))
      (fun q => g (Quotient.out q) • ind q) Finset.univ
    have h3 : (⇑(∑ q, g (Quotient.out q) • ind q) : F → ℂ_[p]) =
        ∑ q, ⇑(g (Quotient.out q) • ind q) := this
    rw [h3]
    funext x
    simp only [Finset.sum_apply]
    symm
    refine (Fintype.sum_eq_single (QuotientGroup.mk x : F ⧸ K) fun q hq => ?_).trans ?_
    · rw [LocallyConstant.coe_smul, Pi.smul_apply, hind, if_neg (Ne.symm hq), smul_zero]
    · rw [LocallyConstant.coe_smul, Pi.smul_apply, hind, if_pos rfl, smul_eq_mul, mul_one]
      have h1 : (QuotientGroup.mk (Quotient.out (QuotientGroup.mk x : F ⧸ K)) : F ⧸ K) =
          QuotientGroup.mk x := QuotientGroup.out_eq' _
      rw [QuotientGroup.eq] at h1
      have h2 := hg x _ (K.inv_mem h1)
      rw [show x * ((Quotient.out (QuotientGroup.mk x : F ⧸ K))⁻¹ * x)⁻¹ =
        Quotient.out (QuotientGroup.mk x : F ⧸ K) by group] at h2
      exact h2
  rw [hdec, map_sum]
  apply Finset.sum_eq_zero
  intro q _
  rw [map_smul, smul_eq_mul]
  by_cases hq : g (Quotient.out q) = 0
  · rw [hq, zero_mul]
  · rw [h _ hq (ind q) (fun x => by
      simp only [ind, LocallyConstant.coe_charFn, Set.indicator_apply]
      constructor
      · intro hx; rw [if_pos hx]; rfl
      · intro hx; rw [if_neg hx]), mul_zero]

theorem exists_openNormalSubgroup_mul_invariant [IsTopologicalGroup F] [CompactSpace F] [TotallyDisconnectedSpace F] {Y : Type}
    (f : LocallyConstant F Y) :
    ∃ N : OpenNormalSubgroup F, ∀ x, ∀ k ∈ (N : Subgroup F), f (x * k) = f x := by
  classical
  have hW : ∀ y : Y, ∃ W ∈ nhds (1 : F), f ⁻¹' {y} * W ⊆ f ⁻¹' {y} := by
    intro y
    have hc := f.isLocallyConstant.isClopen_fiber y
    exact compact_open_separated_mul_right hc.isClosed.isCompact hc.isOpen le_rfl
  choose W hW1 hW2 using hW
  set T := f.range_finite.toFinset with hT
  have hmem : (⋂ y ∈ T, W y) ∈ nhds (1 : F) := (Filter.biInter_finset_mem T).mpr fun y _ => hW1 y
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_interior (s := ⋂ y ∈ T, W y)) (mem_interior_iff_mem_nhds.mpr hmem)
  refine ⟨N, fun x k hk => ?_⟩
  have hk' := interior_subset (hN hk)
  rw [Set.mem_iInter₂] at hk'
  have hk2 := hk' (f x) (by rw [hT, Set.Finite.mem_toFinset]; exact ⟨x, rfl⟩)
  have := hW2 (f x) (Set.mul_mem_mul (show x ∈ f ⁻¹' {f x} from rfl) hk2)
  exact this

end Group
end
end AbsoluteGrothendieck.SecondMomentDistributions.MM
