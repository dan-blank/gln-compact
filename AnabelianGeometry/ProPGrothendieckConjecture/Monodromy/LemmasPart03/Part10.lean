import AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart03.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part10

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.E
open Filter Topology Function Module Polynomial ProPGrothendieck.MotivicMarkedExtensions ProPGrothendieck.MotivicMarkedExtensions.T1 ProPGrothendieck.MotivicMarkedExtensions.T1.K ProPGrothendieck.MotivicMarkedExtensions.T1.K.M
section
variable {k V W : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
theorem trace_aeval_eq_rootMultiplicity (A : End k V) {α m} {u w : k[X]} (h : A.charpoly ∣ (X - C α) ^ (m + 1) * w) (e : u * (X - C α) ^ (m + 1) + w = 1) : (aeval A w).trace k V = A.charpoly.rootMultiplicity α := by
  have z : (A - α • 1) ^ (m + 1) * aeval A w = 0 := by simpa [Algebra.algebraMap_eq_smul_one] using aeval_eq_zero_of_dvd_aeval_eq_zero h A.aeval_self_charpoly
  rw [← LinearMap.finrank_maxGenEigenspace_eq]
  refine LinearMap.IsProj.trace ⟨fun v => (End.mem_maxGenEigenspace ..).2 ⟨m + 1, LinearMap.congr_fun z v⟩, fun v o => ?_⟩
  obtain ⟨n, o⟩ := (End.mem_maxGenEigenspace ..).1 o
  have i : IsIdempotentElem (aeval A (u * (X - C α) ^ (m + 1))) := by simpa [IsIdempotentElem, mul_add, mul_assoc, z, Algebra.algebraMap_eq_smul_one] using congrArg (aeval A) (show u * (X - C α) ^ (m + 1) * _ = _ * 1 from congrArg _ e)
  rw [eq_sub_of_add_eq' e, map_sub, ← i.pow_succ_eq n, ← map_pow, show (u * (X - C α) ^ (m + 1)) ^ (n + 1) = u ^ (n + 1) * (X - C α) ^ (m * (n + 1) + 1) * (X - C α) ^ n by rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add]; congr 2; ring, map_mul]
  simp [Algebra.algebraMap_eq_smul_one, o]
omit [FiniteDimensional k V] in
theorem eigenvalue_eq_one_of_forall_fixed {β} {A : End k V} (h : ∀ v, A v = v) (o : A.HasEigenvalue β) : β = 1 := o.exists_hasEigenvector.elim fun v o => smul_left_injective _ o.2 (o.apply_eq_smul.symm.trans ((h v).trans (one_smul ..).symm))
theorem charpoly_eq_of_trace_pow_eq [CharZero k] [IsAlgClosed k] (A : End k V) (B : End k W) (h : ∀ n, (A ^ n).trace k V = (B ^ n).trace k W) : A.charpoly = B.charpoly := by
  classical
  rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic A.charpoly_monic, (IsAlgClosed.splits _).eq_prod_roots_of_monic B.charpoly_monic, show A.charpoly.roots = B.charpoly.roots from Multiset.ext' fun α => ?_]
  obtain ⟨g, e, n⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ (A.charpoly_monic.mul B.charpoly_monic).ne_zero α
  obtain ⟨u, w, c⟩ := ((irreducible_X_sub_C α).coprime_iff_not_dvd.2 n).pow_left (m := rootMultiplicity α (A.charpoly * B.charpoly) + 1)
  have d := (dvd_of_eq e).trans (mul_dvd_mul (pow_dvd_pow _ (Nat.le_succ _)) (dvd_mul_left g w))
  rw [count_roots, count_roots, ← Nat.cast_inj (R := k), ← trace_aeval_eq_rootMultiplicity A ((dvd_mul_right ..).trans d) c, ← trace_aeval_eq_rootMultiplicity B ((dvd_mul_left ..).trans d) c]
  simp only [aeval_eq_sum_range, map_sum, map_smul, h]
end
variable {p : ℕ} [Fact p.Prime] {κ F Γ : Type} [Field κ] [IsAlgClosed κ] [Field F] [Algebra κ F] [IsAlgClosed F] [Group Γ] {r : ℕ} {C : Fin r → IntermediateField κ F}
set_option maxHeartbeats 800000 in
theorem curve_class_action_one_mul {ϖ : Γ → κ → κ} {σ : Γ →* Equiv.Perm (Fin r)} {a : Γ → Fin r → RingAut F} {ρ : Γ → End ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p C)} (h : ∀ i, ∀ z ∈ C i, ∀ e e', a (e' * e) i z = a e' (σ e i) (a e i z)) (sy : ∀ e, AbsoluteGenusZero.IsCurvePermutingAction C (ϖ e) (σ e) (a e) (ρ e)) : 
    (∀ l, ρ 1 l = l) ∧ ∀ e' e l, ρ (e' * e) l = ρ e' (ρ e l) := by
  refine ⟨fun l => funext fun i => Subtype.ext (funext fun v => ?_), fun e' e l => funext ((σ e').surjective.forall.2 ((σ e).surjective.forall.2 fun i => Subtype.ext (funext fun v => ?_)))⟩
  · have y := sy 1
    rw [map_one σ] at y
    let t : Ge (C i) := ⟨.ofRingEquiv (f := (a 1 i).symm) fun z => (a 1 i).symm_apply_eq.2 (by simpa using h i z z.2 1 1), algEquiv_mem_geometric_group _⟩
    exact ((y i).2.2 l (t * v * t⁻¹) v fun z => ((a 1 i).apply_symm_apply _).symm).trans (conj_invariant_of_hasTopPowerWeightCofinally (mem_hasTopPowerWeightCofinally_of_mem_span (l i).2) ..)
  have y := sy (e' * e)
  rw [map_mul σ] at y
  obtain ⟨u', w'⟩ := exists_intertwining_geometric_element (sy e') (σ e i) v
  obtain ⟨u, w⟩ := exists_intertwining_geometric_element (sy e) i u'
  let t : Ge (C i) := ⟨.ofRingEquiv (f := ((a e i).trans (a e' (σ e i))).trans (a (e' * e) i).symm) fun z => (a (e' * e) i).symm_apply_eq.2 (h i z z.2 e e').symm, algEquiv_mem_geometric_group _⟩
  have ht z : a (e' * e) i (t.1 z) = a e' (σ e i) (a e i z) := (a _ i).apply_symm_apply _
  exact ((y i).2.2 l (t * u * t⁻¹) v (t.1.surjective.forall.2 fun z => by simp [ht, ← w]; exact w' _)).trans ((conj_invariant_of_hasTopPowerWeightCofinally (mem_hasTopPowerWeightCofinally_of_mem_span (l i).2) ..).trans (((sy e' _).2.2 _ u' v w').trans ((sy e i).2.2 l u u' w)).symm)
theorem finite_curve_classes [CharZero κ] [Algebra.IsAlgebraic ℚ κ] (h : ∀ i, Cv (C i) ∅) : Module.Finite ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p C) :=
  have : ∀ i, Module.Finite ℂ_[p] (Submodule.span ℂ_[p] (AbsoluteGenusZero.PadicComplexHoms p (MaxProPUnramifiedKernel (C i) ∅ p : Set (Ge (C i))))) := fun i => by
    obtain ⟨_, z, -, -, b2⟩ := AbsoluteGenusZero.completeCurveMapsFreeValues_holds p κ F (C i) ⟨(IsAlgClosed.lift : κ →ₐ[ℚ] PadicAlgCl p).toRingHom⟩ (h i)
    exact .of_injective (LinearMap.funLeft ℂ_[p] ℂ_[p] z ∘ₗ Submodule.subtype _) fun u v e => Subtype.ext (b2.injOn (mem_hasTopPowerWeightCofinally_of_mem_span u.2) (mem_hasTopPowerWeightCofinally_of_mem_span v.2) e)
  inferInstance
end ProPGrothendieck.MonodromyTensorLemmas.E
