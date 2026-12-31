import ForMathlib.Compatibility02.ScopedAutomation
import ForMathlib.Compatibility.ShortNames
import ForMathlib.SumInjOnLemmas
import ForMathlib.MatrixLemmas

open Module

theorem FreeGroup.center_eq_bot_of_nontrivial {α : Type*} [Nontrivial α] :
    Subgroup.center (FreeGroup α) = ⊥ := by
  classical
  refine (Subgroup.eq_bot_iff_forall _).2 fun x hx => ?_
  rw [← toWord_eq_nil_iff]
  rcases hw : x.toWord with _ | ⟨p, w⟩
  · rfl
  obtain ⟨c, hc⟩ := exists_ne p.1
  have h1 : (of c * x).toWord = (c, true) :: p :: w := by
    rw [toWord_mul, toWord_of, List.singleton_append, reduce.cons, reduce_toWord, hw]
    simp [hc]
  have h2 := toWord_mul_sublist x (of c)
  rw [← Subgroup.mem_center_iff.1 hx (of c), h1, hw, toWord_of] at h2
  exact absurd (congrArg Prod.fst (List.cons.inj (h2.eq_of_length (by simp))).1) hc

theorem finrank_span_le_ncard {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [StrongRankCondition R] (s : Set M) (hs : s.Finite) :
    finrank R (Submodule.span R s) ≤ s.ncard :=
  have := hs.fintype
  Set.ncard_eq_toFinset_card' s ▸ finrank_span_le_card s

theorem Setoid.gc_map_comap {α β : Type*} {f : α → β} :
    GaloisConnection (fun s => Setoid.map s f) (Setoid.comap f) := fun _ _ =>
  ⟨fun h x y hxy => h (Relation.EqvGen.rel _ _ ⟨x, y, hxy, rfl, rfl⟩),
    fun h => Setoid.eqvGen_le (by rintro _ _ ⟨x, y, hxy, rfl, rfl⟩; exact h hxy)⟩

theorem WithZeroMulInt.toNNReal_eq_zpow_log {e : NNReal} (he : e ≠ 0)
    {x : WithZero (Multiplicative ℤ)} (hx : x ≠ 0) : toNNReal he x = e ^ x.log := by
  rw [toNNReal_neg_apply he hx, WithZero.toAdd_unzero_eq_log]

theorem Ideal.absNorm_eq_natCard {S : Type*} [CommRing S] [IsDedekindDomain S] [Module.Free ℤ S]
    (I : Ideal S) : absNorm I = Nat.card (S ⧸ I) := by
  rw [absNorm_apply, ← Submodule.cardQuot_apply]

theorem Valuation.exists_map_eq_of_map_sum_eq_zero {R Γ : Type*} [Ring R]
    [LinearOrderedCommMonoidWithZero Γ] (v : Valuation R Γ) {ι : Type*} {s : Finset ι} {f : ι → R}
    {k : ι} (hk : k ∈ s) (hs : v (f k) ≠ 0) (h : v (∑ i ∈ s, f i) = 0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ v (f i) ≠ 0 ∧ v (f j) ≠ 0 ∧ v (f i) = v (f j) := by
  classical
  by_contra! hne
  obtain ⟨c, hck, hc⟩ := Finset.exists_max_image s (fun i => v (f i)) ⟨k, hk⟩
  have hvc : 0 < v (f c) := (zero_lt_iff.2 hs).trans_le (hc k hk)
  apply hvc.ne
  rw [← h]
  refine map_sum_eq_of_lt v hck fun i hi => ?_
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
  by_cases hfi : v (f i) = 0
  · rwa [hfi]
  · exact lt_of_le_of_ne (hc i hi.1) (hne i hi.1 c hck hi.2 hfi hvc.ne')

theorem Valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic {K A Γ : Type*} [Field K] [Ring A]
    [Algebra K A] [LinearOrderedCommGroupWithZero Γ] (v : Valuation A Γ) {x : A}
    (hx : IsAlgebraic K x) :
    ∃ (n : ℕ) (r : K), 0 < n ∧ n ≤ (minpoly K x).natDegree ∧ v x ^ n = v (algebraMap K A r) := by
  have : Nontrivial A := ⟨0, 1, ne_of_apply_ne v (by simp)⟩
  obtain hx0 | hx0 := eq_or_ne (v x) 0
  · exact ⟨1, 0, one_pos, Nat.one_le_of_lt (minpoly.natDegree_pos hx.isIntegral), by simp [hx0]⟩
  have hne := minpoly.aeval K x
  rw [Polynomial.aeval_eq_sum_range] at hne
  obtain ⟨i, hid, j, hjd, hij, hi0, hj0, hv⟩ :=
    exists_map_eq_of_map_sum_eq_zero v (Finset.self_mem_range_succ (minpoly K x).natDegree)
      (by simp [minpoly.monic hx.isIntegral, hx0]) ((congrArg v hne).trans (map_zero v))
  simp only [Algebra.smul_def, map_mul, map_pow] at hv
  rw [Finset.mem_range, Nat.lt_add_one_iff] at hid hjd
  wlog hji : j < i generalizing i j with ih
  · exact ih j hjd i hid hij.symm hj0 hi0 hv.symm (by order)
  refine ⟨i - j, (minpoly K x).coeff j / (minpoly K x).coeff i,
    Nat.sub_pos_of_lt hji, (Nat.sub_le _ _).trans hid, ?_⟩
  rw [pow_sub_of_lt (v x) hji, ← comap_apply, map_div₀, comap_apply, comap_apply, ← div_eq_mul_inv]
  refine (div_eq_div_iff ?_ ?_).2 ((mul_comm _ _).trans hv)
  · simp [hx0]
  · rw [Algebra.smul_def, map_mul, map_pow, mul_ne_zero_iff] at hi0
    exact hi0.left

theorem Polynomial.IsRoot.mapBy {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) {x : R}
    {p : Polynomial R} (h : IsRoot p x) : IsRoot (p.map f) (f x) := by
  rw [IsRoot, eval_map_apply, h.eq_zero, f.map_zero]

@[to_additive] theorem Subgroup.index_pos {G : Type*} [Group G] {H : Subgroup G} [H.FiniteIndex] :
    0 < H.index :=
  Nat.pos_of_ne_zero FiniteIndex.index_ne_zero

section
variable {R M M₂ M₃ : Type*} [Ring R] [AddCommGroup M] [AddCommGroup M₂] [AddCommGroup M₃]
  [Module R M] [Module R M₂] [Module R M₃] {f : M →ₗ[R] M₂} (hf : Function.Surjective f)

noncomputable def LinearMap.liftOfSurjective :
    {g : M →ₗ[R] M₃ // ker f ≤ ker g} ≃ (M₂ →ₗ[R] M₃) where
  toFun := fun ⟨g, hg⟩ ↦ (ker f).liftQ g hg ∘ₗ (f.quotKerEquivOfSurjective hf).symm
  invFun h := ⟨h.comp f, fun x hx ↦ by simp [mem_ker.mp hx]⟩
  left_inv := fun ⟨g, hg⟩ ↦ by ext; simp
  right_inv h := by
    ext n
    obtain ⟨m, rfl⟩ := hf n
    simp

@[simp] theorem LinearMap.equivOfSurjective_apply {g : M →ₗ[R] M₃} (hg : ker f ≤ ker g) {m : M} :
    (f.liftOfSurjective hf) ⟨g, hg⟩ (f m) = g m := by
  simp [liftOfSurjective]
end

theorem isIntegral_algebraMap_iff_of_faithful {R A B : Type*} [CommRing R] [CommRing A] [Ring B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B] {x : A} [FaithfulSMul A B] :
    IsIntegral R (algebraMap A B x) ↔ IsIntegral R x :=
  isIntegral_algebraMap_iff
