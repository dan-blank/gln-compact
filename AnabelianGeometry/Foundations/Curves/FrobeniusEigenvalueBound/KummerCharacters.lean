import Mathlib
/-! Bridge, abstract half: an additive p-adic eigencharacter of a closed normal subgroup of a Galois group is controlled by the Kummer side. -/
noncomputable section
open Polynomial
namespace PadicSections.G.FrobeniusEigenvalueBound
variable {p : ℕ} [Fact p.Prime]

/-- Continuous p-adic additive characters are separated by characters of p-power order with open kernel. -/
theorem exists_finite_character_ne_one {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] (hp : (p : Ω) ≠ 0) (L : G →* Multiplicative (PadicAlgCl p)) (hL : Continuous L) {z : G} (hz : L z ≠ 1) :
    ∃ (c : ℕ) (ψ : G →* Ωˣ), IsOpen (ψ.ker : Set G) ∧ (∀ y, ψ y ^ p ^ c = 1) ∧ (∀ y, L y = 1 → ψ y = 1) ∧ ψ z ≠ 1 := by
  have hz' : 0 < ‖(L z).toAdd‖ := norm_pos_iff.2 fun h => hz (Multiplicative.toAdd.injective h)
  let U : Subgroup (Multiplicative (PadicAlgCl p)) :=
    { carrier := {x | ‖x.toAdd‖ < ‖(L z).toAdd‖}
      one_mem' := by simpa using hz'
      mul_mem' := fun {a b} ha hb => by
        show ‖a.toAdd + b.toAdd‖ < _
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
      inv_mem' := fun {a} ha => by simpa using ha }
  let f : G →* Multiplicative (PadicAlgCl p) ⧸ U := (QuotientGroup.mk' U).comp L
  have hf : IsOpen (f.ker : Set G) := by
    have : (f.ker : Set G) = {x | ‖(L x).toAdd‖ < ‖(L z).toAdd‖} := by
      ext x; simp only [SetLike.mem_coe, MonoidHom.mem_ker]; exact QuotientGroup.eq_one_iff (N := U) (L x)
    rw [this]
    exact isOpen_lt (continuous_norm.comp (continuous_toAdd.comp hL)) continuous_const
  have : Finite (G ⧸ f.ker) := f.ker.quotient_finite_of_isOpen hf
  have : Finite f.range := Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange f).toEquiv
  have pg : IsPGroup p f.range := by
    rintro ⟨_, y, rfl⟩
    have t : Filter.Tendsto (fun n : ℕ => ‖(p : PadicAlgCl p)‖ ^ n * ‖(L y).toAdd‖) Filter.atTop (nhds 0) := by
      have : ‖(p : PadicAlgCl p)‖ < 1 := by
        rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap']; exact Padic.norm_p_lt_one
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) this).mul_const ‖(L y).toAdd‖
    obtain ⟨n, hn⟩ := (t.eventually_lt_const hz').exists
    refine ⟨n, Subtype.ext ?_⟩
    show f y ^ p ^ n = 1
    rw [← map_pow]
    refine (QuotientGroup.eq_one_iff (N := U) (L (y ^ p ^ n))).2 ?_
    show ‖(L (y ^ p ^ n)).toAdd‖ < _
    rw [map_pow, toAdd_pow, nsmul_eq_mul, norm_mul, Nat.cast_pow, norm_pow]; exact hn
  obtain ⟨c, hc⟩ := IsPGroup.iff_card.1 pg
  have : NeZero ((Monoid.exponent f.range : ℕ) : Ω) := ⟨fun h => by
    obtain ⟨d, -, hd⟩ := (Nat.dvd_prime_pow Fact.out).1 (hc ▸ Group.exponent_dvd_nat_card (G := f.range))
    rw [hd, Nat.cast_pow] at h; exact pow_ne_zero d hp h⟩
  have ne : f.rangeRestrict z ≠ 1 := fun h => lt_irrefl ‖(L z).toAdd‖ ((QuotientGroup.eq_one_iff (N := U) (L z)).1 (congrArg Subtype.val h))
  obtain ⟨χ, hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (G := f.range) (M := Ω) ne
  refine ⟨c, χ.comp f.rangeRestrict, Subgroup.isOpen_mono (H₁ := f.ker) (fun x hx => ?_) hf, fun y => ?_, fun y hy => ?_, hχ⟩
  · rw [MonoidHom.mem_ker, MonoidHom.comp_apply, show f.rangeRestrict x = 1 from Subtype.ext hx, map_one]
  · rw [MonoidHom.comp_apply, ← map_pow, ← hc, pow_card_eq_one', map_one]
  · rw [MonoidHom.comp_apply, show f.rangeRestrict y = 1 from Subtype.ext (by show f y = 1; simp [f, hy]), map_one]

/-- Kummer theory without separability: a character with open kernel and values fixed by the group comes from an element. -/
theorem exists_kummer_element {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] (G : Subgroup (Ω ≃ₐ[K] Ω)) (ψ : G →* Ωˣ)
    (hψ : IsOpen (ψ.ker : Set G)) (hfix : ∀ g y : G, g.1 (ψ y : Ω) = ψ y) : ∃ x : Ω, x ≠ 0 ∧ ∀ y : G, y.1 x = ψ y * x := by
  obtain ⟨V, hV, hVG⟩ := mem_nhds_induced _ _ _ |>.1 (hψ.mem_nhds (one_mem ψ.ker))
  obtain ⟨E, hE, hEV⟩ := (krullTopology_mem_nhds_one_iff K Ω V).1 hV
  let r : G → (E →ₐ[K] Ω) := fun g => (g.1 : Ω →ₐ[K] Ω).comp E.val
  have rψ : ∀ g g' : G, r g = r g' → ψ g = ψ g' := fun g g' h => by
    have : (g⁻¹ * g' : G) ∈ ψ.ker := hVG (hEV ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => by
      show g.1⁻¹ (g'.1 x) = x
      rw [← show g.1 x = g'.1 x from DFunLike.congr_fun h ⟨x, hx⟩]; exact g.1.symm_apply_apply x))
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at this; exact this
  let T := Set.range r
  have : Fintype T := Fintype.ofFinite _
  let s : T → G := fun t => t.2.choose
  have hs : ∀ t : T, r (s t) = t.1 := fun t => t.2.choose_spec
  have li := (linearIndependent_monoidHom E Ω).comp (fun t : T => ((t.1 : E →ₐ[K] Ω) : E →* Ω)) fun t t' h => Subtype.ext (AlgHom.ext fun x => DFunLike.congr_fun h x)
  obtain ⟨m, hm⟩ : ∃ m : E, ∑ t : T, ((ψ (s t))⁻¹ : Ωˣ).1 * t.1 m ≠ 0 := by
    by_contra h
    push Not at h
    have := Fintype.linearIndependent_iff.1 li (fun t => ((ψ (s t))⁻¹ : Ωˣ).1) (funext fun m => by simpa using h m) ⟨r 1, 1, rfl⟩
    exact Units.ne_zero _ this
  refine ⟨_, hm, fun y => ?_⟩
  have hy : ∀ t : T, r (y * s t) = (y.1 : Ω →ₐ[K] Ω).comp t.1 := fun t => by rw [← hs t]; rfl
  let e : T → T := fun t => ⟨(y.1 : Ω →ₐ[K] Ω).comp t.1, y * s t, hy t⟩
  have ei : Function.Injective e := fun t t' h => Subtype.ext (AlgHom.ext fun x => y.1.injective (DFunLike.congr_fun (congrArg Subtype.val h) x))
  rw [map_sum, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun t _ => ?_).trans ((Equiv.ofBijective e (Finite.injective_iff_bijective.1 ei)).sum_comp fun t => (ψ y).1 * (((ψ (s t))⁻¹ : Ωˣ).1 * t.1 m))
  have h1 : ψ (s (e t)) = ψ y * ψ (s t) := by rw [← map_mul]; exact rψ _ _ ((hs _).trans (hy t).symm)
  have h2 : y.1 (((ψ (s t))⁻¹ : Ωˣ) : Ω) = ((ψ (s t))⁻¹ : Ωˣ) := by rw [Units.val_inv_eq_inv_val, map_inv₀, hfix]
  rw [map_mul, h2]
  show _ = _ * (((ψ (s (e t)))⁻¹ : Ωˣ).1 * y.1 (t.1 m))
  rw [h1, mul_inv, Units.val_mul, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]

/-- The word `∏ (k i y) ^ n i`, seen by every homomorphism to a commutative group. -/
theorem exists_word {G : Type} [Group G] (k : ℕ → G) (n : ℕ → ℤ) (N : ℕ) :
    ∃ z : G, ∀ (A : Type) [CommGroup A] (f : G →* A), f z = ∏ i ∈ Finset.range N, f (k i) ^ n i := by
  induction N with
  | zero => exact ⟨1, fun A _ f => by simp⟩
  | succ N ih => obtain ⟨z, hz⟩ := ih; exact ⟨z * k N ^ n N, fun A _ f => by rw [map_mul, hz, map_zpow, Finset.prod_range_succ]⟩

/-- Core of the bridge. `G` normal in the Galois group, fixing the roots of unity; `φ` raises them to the power `q`. If the polynomial `R`
in the action of `φ` kills every Kummer class that `I` does not see, then `R (q * a) = 0` for every eigenvalue `a` of `φ` on additive characters trivial on `I`. -/
theorem aeval_eq_zero_of_kummer {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω] (hp : (p : Ω) ≠ 0)
    (G : Subgroup (Ω ≃ₐ[K] Ω)) [CompactSpace G] (φ : Ω ≃ₐ[K] Ω) (hG : ∀ (i : ℕ) (y : G), (φ ^ i)⁻¹ * y.1 * φ ^ i ∈ G) (q : ℕ)
    (hφ : ∀ u : Ω, IsOfFinOrder u → φ u = u ^ q) (hμ : ∀ (g : G) (u : Ω), IsOfFinOrder u → g.1 u = u) (I : Set G) (R : ℤ[X])
    (hR : ∀ (c : ℕ) (x : Ω), x ≠ 0 → (∀ g : G, g.1 x ^ p ^ c = x ^ p ^ c) → (∀ g ∈ I, g.1 x = x) →
      ∀ g : G, g.1 (∏ i ∈ Finset.range (R.natDegree + 1), (φ ^ i) x ^ R.coeff i) = ∏ i ∈ Finset.range (R.natDegree + 1), (φ ^ i) x ^ R.coeff i)
    (L : G →* Multiplicative (PadicAlgCl p)) (hL : Continuous L) (hI : ∀ g ∈ I, L g = 1) (a : PadicAlgCl p)
    (ha : ∀ g g' : G, g'.1 * φ = φ * g.1 → (L g).toAdd = a * (L g').toAdd) (y : G) (hy : L y ≠ 1) :
    aeval ((q : PadicAlgCl p) * a) R = 0 := by
  let k : ℕ → G := fun i => ⟨_, hG i y⟩
  have hk : ∀ i, (L (k i)).toAdd = a ^ i * (L y).toAdd := fun i => by
    induction i with
    | zero => rw [show k 0 = y from Subtype.ext (by simp [k]), pow_zero, one_mul]
    | succ i ih => rw [ha (k (i + 1)) (k i) (by simp only [k, pow_succ]; group), ih, pow_succ']; ring
  obtain ⟨z, hz⟩ := exists_word k (fun i => (q : ℤ) ^ i * R.coeff i) (R.natDegree + 1)
  have hLz : (L z).toAdd = aeval ((q : PadicAlgCl p) * a) R * (L y).toAdd := by
    rw [hz, toAdd_prod, aeval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [toAdd_zpow, hk, zsmul_eq_mul, zsmul_eq_mul]; push_cast; ring
  by_contra h
  have hz1 : L z ≠ 1 := fun e => mul_ne_zero h (fun e => hy (Multiplicative.toAdd.injective e)) (hLz.symm.trans (by rw [e]; rfl))
  obtain ⟨c, ψ, ho, hN, hψL, hψz⟩ := exists_finite_character_ne_one Ω hp L hL hz1
  have tors : ∀ g, IsOfFinOrder (ψ g : Ω) := fun g => isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ c, pow_pos (Fact.out : p.Prime).pos _, by rw [← Units.val_pow_eq_pow_val, hN, Units.val_one]⟩
  obtain ⟨x, x0, hx⟩ := exists_kummer_element G ψ ho fun g g' => hμ g _ (tors g')
  have hφi : ∀ (i : ℕ) (u : Ω), IsOfFinOrder u → (φ ^ i) u = u ^ q ^ i := fun i u hu => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, hφ u hu, ← pow_mul, ← pow_succ']
  have key := hR c x x0 (fun g => by rw [hx, mul_pow, ← Units.val_pow_eq_pow_val, hN, Units.val_one, one_mul]) (fun g hg => by rw [hx, hψL g (hI g hg), Units.val_one, one_mul]) y
  have act : ∀ i, y.1 ((φ ^ i) x) = (ψ (k i) ^ q ^ i : Ωˣ) * (φ ^ i) x := fun i => by
    have : y.1 ((φ ^ i) x) = (φ ^ i) ((k i).1 x) := by simp [k, AlgEquiv.mul_apply]
    rw [this, hx, map_mul, hφi i _ (tors _), Units.val_pow_eq_pow_val]
  apply hψz
  rw [hz]
  have n0 : ∏ i ∈ Finset.range (R.natDegree + 1), (φ ^ i) x ^ R.coeff i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ ((_root_.map_ne_zero _).2 x0)
  rw [map_prod] at key
  simp only [map_zpow₀, act, mul_zpow, Finset.prod_mul_distrib] at key
  have := (mul_eq_right₀ n0).1 key
  refine Units.ext (Eq.trans ?_ this)
  rw [Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [zpow_mul, ← Units.val_zpow_eq_zpow_val]; norm_cast

/-- From the root to the absolute value: `R = P * (X ^ m - 1)` with the Weil bound for `P`. -/
theorem norm_sq_mul_le_one {q m : ℕ} (hq : 1 ≤ q) (hm : 0 < m) (P : ℤ[X]) (hP : ∀ α ∈ (P.map (Int.castRingHom ℂ)).roots, ‖α‖ ^ 2 = (q : ℝ)) (P0 : P.Monic)
    (a : PadicAlgCl p) (ha : aeval ((q : PadicAlgCl p) * a) (P * (X ^ m - 1)) = 0) (ι : PadicAlgCl p →+* ℂ) : ‖ι a‖ ^ 2 * q ≤ 1 := by
  have q0 : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have e : ‖ι (q * a)‖ ^ 2 = q * (‖ι a‖ ^ 2 * q) := by rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]; ring
  have b : ‖ι (q * a)‖ ^ 2 ≤ q := by
    rw [map_mul, mul_eq_zero] at ha
    obtain h | h := ha
    · refine (hP _ ((mem_roots (P0.map _).ne_zero).2 ?_)).le
      rw [IsRoot, eval_map, show Int.castRingHom ℂ = ι.comp (algebraMap ℤ (PadicAlgCl p)) from RingHom.ext_int _ _, ← hom_eval₂, ← aeval_def, h, map_zero]
    · have h1 : ι (q * a) ^ m = 1 := by rw [← map_pow, show ((q : PadicAlgCl p) * a) ^ m = 1 from sub_eq_zero.1 (by simpa [map_sub, map_pow] using h), map_one]
      rw [(pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').1 (by rw [← norm_pow, h1, norm_one]), one_pow]; exact_mod_cast hq
  rw [e] at b
  exact (mul_le_iff_le_one_right q0).1 b
end PadicSections.G.FrobeniusEigenvalueBound
