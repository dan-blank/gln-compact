import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.SumOfConjugates
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.SeriesLinearity
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.FiniteExtension
import AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.Main

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace Topology
section
variable {p : ℕ} [Fact p.Prime] {Γ : Type} [Group Γ] [TopologicalSpace Γ] (r : Γ →* padicAbsGaloisGroup p) (B : Subgroup Γ) (In : Γ → Prop)
structure isBasePointData : Prop where
  cr : Continuous r
  cl : IsClosed (B : Set Γ)
  bi : ∀ s ∈ B, r s = 1 → In s
  nb : ∀ U ∈ nhds (1 : Γ), ∀ᶠ t in nhds 1, ∃ s ∈ U, s ∈ B ∧ r s = t
  fp : ∀ (E n : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [Fintype n] [DecidableEq n] (π : E →* Γ) (ρ : E →* Matrix n n ℚ_[p]),
      Continuous π → IsOpen (π.range : Set Γ) → Continuous ρ → (∀ e i j, ‖ρ e i j‖ ≤ 1) → (∀ e, In (π e) → ρ e = 1) →
      ∃ Θ, EventuallyMatrixRelation (π ⁻¹' B) (r ∘ π) ρ (SenExponentialRelation Θ) ∧ (∀ (w : n → ℤ) (P : GL n ℂ_[p]), Θ * P.1 = P.1 * diagonal (fun i => (w i : ℂ_[p])) →
        EventuallyMatrixRelation (π ⁻¹' B) (r ∘ π) ρ fun c P P' => P' = P * diagonal fun i => c ^ w i) ∧ ∀ g Ξ, EventuallyMatrixRelation {e | g⁻¹ * π e * g ∈ B} (r ∘ π) ρ (SenExponentialRelation Ξ) →
        ∀ Φ, IsHiggsFieldIndependent {A | ∀ e, Commute A (ρ e)} Θ Φ → Φ.eval (fun x => Ξ x.1 x.2) = Φ.eval fun x => Θ x.1 x.2
variable {X : Fr p} {E : Type} [Group E] [TopologicalSpace E] (pr : E →* X.E) (π : E →* Γ) (rb : X.E →* padicAbsGaloisGroup p)
structure isFrameBelow : Prop extends isBasePointData r B In where
  c1 : Continuous pr
  c2 : Continuous π
  c3 : Continuous rb
  sj : Function.Surjective pr
  op : IsOpenMap π
  cm : ∀ e, rb (pr e) = r (π e)
  chi : ∀ x, X.χ x = padicCyclotomicChar (rb x)
  geo : ∀ x ∈ X.G, rb x = 1
  inj : ∀ x, X.κ x = 1 → rb x = 1 → x = 1
  lj : ∀ q, ∃ e, pr e = X.j q ∧ π e = 1
  ine : ∀ e, In (π e) → ∃ q, X.κ (pr e) = X.κ (X.j q)
variable {n : Type} [Fintype n] [DecidableEq n]
theorem exp_conj_mul_eq_mul_exp (U : GL n ℂ_[p]) (A : Matrix n n ℂ_[p]) : exp (U.1 * A * U⁻¹.1) * U.1 = U.1 * exp A := by
  have : exp (ConjAct.toConjAct U • A) = ConjAct.toConjAct U • exp A := by
    simp only [exp_eq_tsum_rat, ← tsum_const_smul']
    simp only [ConjAct.units_smul_def, Units.conj_pow, mul_smul_comm, smul_mul_assoc]
  simp only [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct] at this
  rw [this, Units.inv_mul_cancel_right]
omit [DecidableEq n] in
theorem map_smul_bc_mul (σ : padicAbsGaloisGroup p) (A : Matrix n n ℚ_[p]) (P : Matrix n n ℂ_[p]) : (bc A * P).map (σ • ·) = bc A * P.map (σ • ·) := by
  have := Matrix.map_mul (L := bc A) (M := P) (f := MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] σ)
  refine this.trans (congrArg (· * _) (Eq.symm ?_))
  ext i j; exact (padicAbsGalois_smul_algebraMap σ _).symm
theorem nv_preimage_coe_iff [IsTopologicalGroup E] (U : Subgroup E) (o : IsOpen (U : Set E)) (S : Set E) (a : E → padicAbsGaloisGroup p) (ρ : E → Matrix n n ℚ_[p]) (R) :
    EventuallyMatrixRelation (((↑) : U → E) ⁻¹' S) (fun e => a e) (fun e => ρ e) R ↔ EventuallyMatrixRelation S a ρ R := by
  refine exists_congr fun P => ?_
  rw [show nhds (1 : E) = map ((↑) : U → E) (nhds 1) from (o.isOpenEmbedding_subtypeVal.map_nhds_eq (1 : U)).symm, eventually_map]; rfl
variable {ρ : X.E →* Matrix n n ℚ_[p]}
theorem exists_openNormal_integral_commuting (h : IsOuterRepresentation ρ) : ∃ U : OpenNormalSubgroup X.E, ∀ x ∈ U, (∀ i j, ‖ρ x i j‖ ≤ 1) ∧ (∀ q, X.κ x = X.κ (X.j q) → ρ x = 1) ∧ ∀ q, Commute (ρ (X.j q)) (ρ x) := by
  have f : (Set.range (ρ ∘ X.j)).Finite := IsLocallyConstant.range_finite ((IsLocallyConstant.iff_eventually_eq _).2 fun q => by
    have : Tendsto (q⁻¹ * ·) (nhds q) (nhds 1) := (continuous_const_mul q⁻¹).tendsto' _ _ (by simp)
    filter_upwards [this h.2.2] with y m
    have m : ρ (X.j (q⁻¹ * y)) = 1 := m
    simpa [← map_mul] using congrArg (ρ (X.j q) * ·) m)
  obtain ⟨U, k⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := ρ ⁻¹' ((Set.range (ρ ∘ X.j) \ {1})ᶜ ∩ ⋂ i, ⋂ j, {A | A i j ∈ Metric.closedBall 0 1}))
    ((((f.subset Set.sdiff_subset).isClosed.isOpen_compl).inter (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      (IsUltrametricDist.isOpen_closedBall _ one_ne_zero).preimage (continuous_id.matrix_elem i j))).preimage h.1) (by
      simp only [Set.mem_preimage, map_one, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨by simp, fun i j => by by_cases e : i = j <;> simp [one_apply, e]⟩)
  have a : ∀ x ∈ U, ∀ q, X.κ x = X.κ (X.j q) → ρ x = 1 := fun x m q e => by
    have : ρ ((X.j q)⁻¹ * x) = 1 := h.2.1 (show X.κ _ = 1 by simp [e])
    by_contra o
    exact (k m).1 ⟨⟨q, by simpa [← map_mul] using (congrArg (ρ (X.j q) * ·) this).symm⟩, o⟩
  refine ⟨U, fun x m => ⟨fun i j => by simpa using Set.mem_iInter₂.1 (k m).2 i j, a x m, fun q => ?_⟩⟩
  have := a (x * (X.j q * x⁻¹ * (X.j q)⁻¹)) (mul_mem m (U.isNormal'.conj_mem _ (inv_mem m) _)) (X.κ x q * q⁻¹) (by rw [map_mul X.j, (X.inn x q).1, map_inv]; simp [mul_assoc])
  simpa [← map_mul, mul_assoc, Commute, SemiconjBy] using (congrArg (· * ρ (X.j q * x)) this).symm
variable {r B In pr π rb} [IsTopologicalGroup E] [CompactSpace E] (D : isFrameBelow r B In pr π rb)
include D
theorem eval_eq_of_isHiggsFieldIndependent (h : IsOuterRepresentation ρ) : ∃ Θ, EventuallyMatrixRelation (π ⁻¹' B) (r ∘ π) (ρ ∘ pr) (SenExponentialRelation Θ) ∧ (∀ (w : n → ℤ) (P : GL n ℂ_[p]), Θ * P.1 = P.1 * diagonal (fun i => (w i : ℂ_[p])) →
    EventuallyMatrixRelation (π ⁻¹' B) (r ∘ π) (ρ ∘ pr) fun c P P' => P' = P * diagonal fun i => c ^ w i) ∧ ∀ g Ξ, EventuallyMatrixRelation {e | g⁻¹ * π e * g ∈ B} (r ∘ π) (ρ ∘ pr) (SenExponentialRelation Ξ) →
    ∀ Φ, IsHiggsFieldIndependent (Set.range (ρ ∘ X.j)) Θ Φ → Φ.eval (fun x => Ξ x.1 x.2) = Φ.eval fun x => Θ x.1 x.2 := by
  obtain ⟨U, k⟩ := exists_openNormal_integral_commuting h
  have o : IsOpen (U.toSubgroup.comap pr : Set E) := U.isOpen.preimage D.c1
  have : CompactSpace (U.toSubgroup.comap pr) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ o).isCompact
  obtain ⟨Θ, a, b, c⟩ := D.fp (U.toSubgroup.comap pr) n (π.comp (Subgroup.subtype _)) (ρ.comp (pr.comp (Subgroup.subtype _))) (D.c2.comp continuous_subtype_val)
    (by rw [MonoidHom.range_comp, Subgroup.range_subtype]; exact D.op _ o) (h.1.comp (D.c1.comp continuous_subtype_val)) (fun e => (k _ e.2).1)
    fun e m => (D.ine e m).elim (k _ e.2).2.1
  exact ⟨Θ, (nv_preimage_coe_iff _ o _ _ _ _).1 a, fun w P e => (nv_preimage_coe_iff _ o _ _ _ _).1 (b w P e), fun g Ξ e Φ l => c g Ξ ((nv_preimage_coe_iff _ o _ _ _ _).2 e) Φ
    fun T θ u v => l T θ u (by rintro _ ⟨q, rfl⟩; exact v _ fun e => (k _ e.2).2.2 q)⟩
omit [CompactSpace E] [IsTopologicalGroup E] in
theorem isSenOperator_comp_section (h : IsOuterRepresentation ρ) {H : Subgroup (padicInertiaSubgroup p)} {s : H →* X.E} (c : Continuous s) (hs : ∀ t, rb (s t) = t ∧ ∃ e, pr e = s t ∧ π e ∈ B) {Θ}
    (v : EventuallyMatrixRelation (π ⁻¹' B) (r ∘ π) (ρ ∘ pr) (SenExponentialRelation Θ)) : IsSenOperator (ρ.comp s) Θ := by
  obtain ⟨U, k⟩ := exists_openNormal_integral_commuting h
  obtain ⟨P, v⟩ := v
  have u : (U : Set X.E) ∈ nhds 1 := U.isOpen.mem_nhds (one_mem _)
  have := D.op.image_mem_nhds (v.and (D.c1.tendsto' 1 1 (map_one _) u))
  rw [map_one] at this
  refine ⟨P, ?_⟩
  filter_upwards [(continuous_subtype_val.comp continuous_subtype_val).tendsto' (1 : H) 1 rfl (D.nb _ this), c.tendsto' 1 1 (map_one _) u]
  rintro t ⟨_, ⟨e', ⟨a1, a2⟩, rfl⟩, a3, a4⟩ m
  obtain ⟨b1, e, b2, b3⟩ := hs t
  have a4 : r (π e') = t.1.1 := a4
  obtain ⟨q, w⟩ := D.ine (e'⁻¹ * e) (D.bi _ (by simpa using mul_mem (inv_mem a3) b3) (by simp [a4, ← D.cm e, b2, b1]))
  have z := (k _ (by simpa [b2] using mul_mem (inv_mem a2) m)).2.1 q w
  have z : ρ (s t) = ρ (pr e') := by simpa [← map_mul, b2] using congrArg (ρ (pr e') * ·) z
  have := a1 a3
  simp only [Function.comp, a4, ← z] at this
  exact this
end
section
variable {p : ℕ} [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {g : ℕ} {a b : Fin g → Q}
theorem prime_dvd_sub_of_generators (hP : ProP p Q) (sf : IsProPSurfaceGroup p a b) {l m : Q →* Multiplicative ℤ_[p]} (cl : Continuous l) (cm : Continuous m)
    (h : ∀ i, (p : ℤ_[p]) ∣ (l (Sum.elim a b i)).toAdd - (m (Sum.elim a b i)).toAdd) (q : Q) : (p : ℤ_[p]) ∣ (l q).toAdd - (m q).toAdd := by
  refine M.mk_dense hP sf ⟨⟨⟨{q | (p : ℤ_[p]) ∣ (l q).toAdd - (m q).toAdd}, fun u v => ?_⟩, by simp⟩, fun u => ?_⟩ ?_ h q
  · convert dvd_add u v using 1; simp; ring_nf
  · convert dvd_neg.2 u using 1; simp; ring_nf
  · convert (IsUltrametricDist.isClosed_ball (0 : ℤ_[p]) 1).preimage (f := fun q => (l q).toAdd - (m q).toAdd) ((continuous_toAdd.comp cl).sub (continuous_toAdd.comp cm)) using 1
    ext q; simp [PadicInt.norm_lt_one_iff_dvd]
theorem eventually_prime_dvd_hom_apply (hP : ProP p Q) (sf : IsProPSurfaceGroup p a b) : ∀ᶠ q in nhds (1 : Q), ∀ l : Q →* Multiplicative ℤ_[p], Continuous l → (p : ℤ_[p]) ∣ (l q).toAdd := by
  have : ∀ᶠ q in nhds (1 : Q), ∀ c : Fin g ⊕ Fin g → ZMod p, ∀ l : Q →* Multiplicative ℤ_[p], Continuous l → (fun i => PadicInt.toZMod (l (Sum.elim a b i)).toAdd) = c → (p : ℤ_[p]) ∣ (l q).toAdd :=
    eventually_all.2 fun c => by
      by_cases e : ∃ m : Q →* Multiplicative ℤ_[p], Continuous m ∧ (fun i => PadicInt.toZMod (m (Sum.elim a b i)).toAdd) = c
      · obtain ⟨m, cm, rfl⟩ := e
        filter_upwards [(continuous_toAdd.comp cm).tendsto' 1 0 (by simp) (Metric.ball_mem_nhds 0 one_pos)] with q k l cl e
        have := prime_dvd_sub_of_generators hP sf cl cm (fun i => by
          rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, congrFun e i, sub_self]) q
        simpa using dvd_add this ((PadicInt.norm_lt_one_iff_dvd (m q).toAdd).1 (mem_ball_zero_iff.1 k))
      · exact .of_forall fun q l cl k => (e ⟨l, cl, k⟩).elim
  exact this.mono fun q k l cl => k _ l cl rfl
variable (p) in
def trivialModPSubgroup (κ : E →* MulAut Q) : Subgroup E where
  carrier := {e | ∀ l : Q →* Multiplicative ℤ_[p], Continuous l → ∀ q, (p : ℤ_[p]) ∣ (l (κ e q / q)).toAdd}
  mul_mem' {x y} u v l c q := by convert dvd_add (u l c (κ y q)) (v l c q) using 1; simp
  one_mem' l _ q := by simp
  inv_mem' {x} u l c q := by convert dvd_neg.2 (u l c (κ x⁻¹ q)) using 1; simp
variable {κ : E →* MulAut Q} (hP : ProP p Q) (sf : IsProPSurfaceGroup p a b) (ck : Continuous fun x : E × Q => κ x.1 x.2)
include hP sf ck
omit [IsTopologicalGroup E] in
theorem mem_trivialModPSubgroup_of_generators {e : E} (h : ∀ l : Q →* Multiplicative ℤ_[p], Continuous l → ∀ i, (p : ℤ_[p]) ∣ (l (κ e (Sum.elim a b i) / Sum.elim a b i)).toAdd) : e ∈ trivialModPSubgroup p κ := fun l c q => by
  simpa using prime_dvd_sub_of_generators hP sf (l := l.comp (κ e).toMonoidHom) (c.comp (ck.comp (Continuous.prodMk_right e))) c (by simpa using h l c) q
theorem isOpen_trivialModPSubgroup : IsOpen (trivialModPSubgroup p κ : Set E) := Subgroup.isOpen_of_mem_nhds (g := 1) _ (by
  filter_upwards [eventually_all.2 fun i => Continuous.tendsto' (f := fun e => κ e (Sum.elim a b i) / Sum.elim a b i) ((ck.comp (Continuous.prodMk_left _)).div' continuous_const) 1 1 (by simp) (eventually_prime_dvd_hom_apply hP sf)] with e k
  exact mem_trivialModPSubgroup_of_generators hP sf ck fun l c i => k i l c)
omit hP sf ck
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ]
omit [IsTopologicalGroup Q] in
theorem totallyDisconnectedSpace_of_exact [TotallyDisconnectedSpace Γ] [T2Space E] {j : Q →* E} {π : E →* Γ} (cj : Continuous j) (ij : Function.Injective j) (c : Continuous π) (k : π.ker = j.range) : TotallyDisconnectedSpace E := by
  refine ⟨fun S _ h x u y v => ?_⟩
  have s : (x⁻¹ * ·) '' S ⊆ Set.range j := by
    rintro _ ⟨z, w, rfl⟩
    exact k.le (show π _ = 1 by simp [(h.image π c.continuousOn).subsingleton ⟨z, w, rfl⟩ ⟨x, u, rfl⟩])
  have := h.image (x⁻¹ * ·) (by fun_prop)
  rw [← Set.image_preimage_eq_of_subset s, (cj.isClosedEmbedding ij).isInducing.isPreconnected_image] at this
  have := this.subsingleton.image j
  rw [Set.image_preimage_eq_of_subset s] at this
  exact mul_left_cancel (this ⟨x, u, rfl⟩ ⟨y, v, rfl⟩)
omit [IsTopologicalGroup Q] [TotallyDisconnectedSpace Q] in
theorem exists_continuous_conj_action_on_normal [T2Space E] {j : Q →* E} (cj : Continuous j) (ij : Function.Injective j) [j.range.Normal] :
    ∃ κ : E →* MulAut Q, (Continuous fun x : E × Q => κ x.1 x.2) ∧ ∀ e q, j (κ e q) = e * j q * e⁻¹ := by
  let κ : E →* MulAut Q := (MulAut.congr (MonoidHom.ofInjective ij).symm).toMonoidHom.comp MulAut.conjNormal
  have h : ∀ e q, j (κ e q) = e * j q * e⁻¹ := fun e q => MonoidHom.apply_ofInjective_symm ij _
  exact ⟨κ, (cj.isClosedEmbedding ij).isInducing.continuous_iff.2 (by simp only [Function.comp_def, h]; fun_prop), h⟩
omit [TopologicalSpace E] [IsTopologicalGroup E] in
theorem infinite_range_cyclotomicChar_comp (hp : p ≠ 2) {f : E →* padicAbsGaloisGroup p} (h : (f.range : Set (padicAbsGaloisGroup p)) ∈ nhds 1) : Infinite (padicCyclotomicChar.comp f).range := by
  obtain ⟨_, k⟩ := SenTheoryCharts.tb_holds₃ p hp ⟨_, Subgroup.isOpen_of_mem_nhds _ h⟩
  refine Set.infinite_coe_iff.2 fun n => ?_
  obtain ⟨ε, e, l⟩ := Metric.isOpen_iff.1 (((n.image Units.val).subset (Set.sdiff_subset (t := {1}))).isClosed.isOpen_compl) 1 (by simp)
  obtain ⟨_, ⟨⟨x, rfl⟩, -⟩, u, v, -⟩ := k ε e
  exact l (mem_ball_iff_norm.2 v) ⟨⟨_, ⟨x, rfl⟩, rfl⟩, by simpa using u⟩
end
section
variable {p : ℕ} [Fact p.Prime] {Q E Γ : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [Group Γ] [TopologicalSpace Γ] {g : ℕ} {a b : Fin g → Q} {r : Γ →* padicAbsGaloisGroup p} {B : Subgroup Γ} {In : Γ → Prop} {j : Q →* E} {κ : E →* MulAut Q} {π : E →* Γ}
theorem isOpenMap_of_surjective_continuous [IsTopologicalGroup Γ] [TotallySeparatedSpace Γ] (s : Function.Surjective π) (c : Continuous π) : IsOpenMap π :=
  have := s.compactSpace c
  π.isOpenMap_of_sigmaCompact s c
end
end ProPGrothendieck.SurfaceGroupOuterActions.C
