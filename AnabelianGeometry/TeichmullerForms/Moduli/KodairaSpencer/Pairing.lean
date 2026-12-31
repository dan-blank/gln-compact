import AnabelianGeometry.TeichmullerForms.Moduli.Derivations

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Rigidity WithZero

variable {k k' K K' F F' : Type} [Field k] [Field K] [Algebra k K] [Field F] [Algebra K F]

structure IsLiftAt (δ : Derivation k K K) (v : Place K F) (D : Derivation ℤ F F) : Prop where
  map_const : ∀ a, D (algebraMap K F a) = algebraMap K F (δ a)
  mem : ∀ f ∈ v.ring, D f ∈ v.ring

variable [CharZero K] [IsFunctionField K F] (δ : Derivation k K K) {x u t : F} {D D' : Derivation ℤ F F}

namespace KodairaSpencer

theorem eq_add (hc : ∀ c, D (algebraMap K F c) = D' (algebraMap K F c)) (hx : Transcendental K x) (f : F) :
    D f = D' f + derivative K x f * (D x - D' x) :=
  eq_add_of_sub_eq' (derivation_sub_eq (.id F) D (D' : F →+ F) (by simp [add_comm, mul_comm]) (fun c => (hc c).symm) hx f)

variable {δ} in
theorem expand_eq {G : Type} {n : ℕ} (φ : F →+* Series G n K) (hφ : ∀ c, φ (algebraMap K F c) = algebraMap K _ c)
    (hD : ∀ a, D (algebraMap K F a) = algebraMap K F (δ a)) (hx : Transcendental K x) {m : ℤ}
    (hm : ∀ i, Series.sheet i (φ x) = HahnSeries.single m 1) (f : F) :
    φ (D f) = Series.mapCoeff δ.toLinearMap.toAddMonoidHom (φ f) + φ (D x) * φ (derivative K x f) := by
  have h : Series.mapCoeff δ.toLinearMap.toAddMonoidHom (φ x) = 0 := by
    ext i j
    rw [Series.coeff_mapCoeff, Series.coeff_apply, hm]
    simp [HahnSeries.coeff_single, apply_ite δ]
  rw [← sub_eq_iff_eq_add', derivation_sub_eq φ D (Series.mapCoeff δ.toLinearMap.toAddMonoidHom)
    (Series.mapCoeff_mul (.id K) _ (by simp [add_comm, mul_comm])) (fun c => ?_) hx f, h, sub_zero, mul_comm]
  rw [hD, hφ, hφ]
  ext i j
  simp [Algebra.algebraMap_eq_smul_one, Series.coeff_one_eq, apply_ite δ]

end KodairaSpencer
open KodairaSpencer
variable [IsAlgClosed K]

variable {δ} in
theorem IsLiftAt.of_mem {v : Place K F} (hD : ∀ a, D (algebraMap K F a) = algebraMap K F (δ a))
    (ht : v.ord t = 1) (h : D t ∈ v.ring) : IsLiftAt δ v D := ⟨hD, fun _ => derivation_mem_of_uniformizer hD ht h⟩

theorem exists_isLiftAt (v : Place K F) : ∃ D, IsLiftAt δ v D := by
  obtain ⟨t, ht⟩ := v.exists_ord_eq_one
  obtain ⟨D, hD, h⟩ := exists_derivation_apply_eq δ (v.transcendental_of_ord_ne_zero (f := t) (by omega)) 0
  exact ⟨D, .of_mem hD ht (h ▸ zero_mem _)⟩

variable {δ} in
theorem IsLiftAt.iff_valuation_le {v : Place K F} (h : IsLiftAt δ v D') (hx : Transcendental K x)
    (hD : ∀ a, D (algebraMap K F a) = algebraMap K F (δ a)) :
    IsLiftAt δ v D ↔ v.valuation (D x - D' x) ≤ exp (-canonicalDivisor K x v) := by
  obtain ⟨t, ht⟩ := v.exists_ord_eq_one
  have ht' := v.transcendental_of_ord_ne_zero (f := t) (by omega)
  have hv : t ∈ v.ring := v.ord_nonneg_iff.1 (by omega)
  rw [eq_add (fun c => (hD c).trans (h.map_const c).symm) ht', add_sub_cancel_left, map_mul,
    v.valuation_eq_exp ((derivative_ne_zero_iff ht').2 hx), canonicalDivisor_apply x ht,
    mul_le_iff_le_one_right exp_pos, v.valuation_le_one_iff]
  exact ⟨fun h' => sub_mem (h'.mem t hv) (h.mem t hv), fun h' => .of_mem hD ht (by simpa using add_mem h' (h.mem t hv))⟩

omit [CharZero K] in variable {δ} in
theorem KodairaSpencer.finite_support {D : Place K F → Derivation ℤ F F} (hD : ∀ v, IsLiftAt δ v (D v)) (x u : F) :
    Function.HasFiniteSupport fun v : Place K F => v.residue x (D v x * u) := by
  refine ((Place.finite_ord_ne_zero K x).union (Place.finite_ord_ne_zero K u)).subset fun v hv => ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
  have hx := v.ord_nonneg_iff.1 h.1.ge
  exact hv (v.residue_eq_zero_of_mem hx (mul_mem ((hD v).mem x hx) (v.ord_nonneg_iff.1 h.2.ge)))

def kodairaSpencer (x : F) : F →ₗ[K] K where
  toFun u := ∑ᶠ v : Place K F, v.residue x ((exists_isLiftAt δ v).choose x * u)
  map_add' a b := by
    have h := finite_support (fun v : Place K F => (exists_isLiftAt δ v).choose_spec) x
    simpa only [mul_add, map_add] using finsum_add_distrib (h a) (h b)
  map_smul' c a := by simp [mul_finsum]

variable {δ} in
theorem kodairaSpencer_eq (hu : u ∈ sections (2 • canonicalDivisor K x)) {D : Place K F → Derivation ℤ F F}
    (hD : ∀ v, IsLiftAt δ v (D v)) : kodairaSpencer δ x u = ∑ᶠ v : Place K F, v.residue x (D v x * u) := by
  refine finsum_congr fun v => ?_
  have h := (exists_isLiftAt δ v).choose_spec
  by_cases hx : Transcendental K x
  · rw [← sub_eq_zero, ← map_sub, ← sub_mul]
    refine v.residue_eq_zero ?_
    rw [map_mul]
    refine (mul_le_mul' (((hD v).iff_valuation_le hx h.map_const).1 h) (hu v)).trans ?_
    rw [← exp_add, two_nsmul, Finsupp.add_apply, neg_add_cancel_left]
  · obtain ⟨c, rfl⟩ := not_not.1 (mt transcendental_iff_notMem_range.2 hx)
    rw [h.map_const, (hD v).map_const]

theorem kodairaSpencer_change (hx : Transcendental K x) (y u : F) :
    kodairaSpencer δ y u = kodairaSpencer δ x (u * derivative K x y ^ 2) := by
  obtain ⟨D, hD, h₀⟩ := exists_derivation_apply_eq δ hx 0
  have h := fun v : Place K F => (exists_isLiftAt δ v).choose_spec
  rw [← zero_add (kodairaSpencer δ x _), ← finsum_residue K x (D y * u * derivative K x y)]
  refine (finsum_congr fun v => ?_).trans (finsum_add_distrib (finite_residue_ne_zero K _ _) (finite_support h _ _))
  rw [v.residue_eq hx y, eq_add (fun c => ((h v).map_const c).trans (hD c).symm) hx y, h₀, ← map_add]
  congr 1; ring

theorem mul_derivative_pow_mem_sections (hx : Transcendental K x) {y : F} (hy : Transcendental K y) {m : ℕ} :
    u * derivative K x y ^ m ∈ sections (m • canonicalDivisor K x) ↔ u ∈ sections (m • canonicalDivisor K y) := by
  simp only [mem_sections_smul_canonicalDivisor hx, mem_sections_smul_canonicalDivisor hy, mul_assoc, ← mul_pow,
    derivative_mul_derivative hx]

section unramified
variable {E : Type} [Field E] [Algebra K E] [IsFunctionField K E] [Algebra F E] [IsScalarTower K F E]
  (h : ∀ w : Place K E, w.ramificationIndex (IsScalarTower.toAlgHom K F E) = 1) (hx : Transcendental K x)
include h hx

theorem KodairaSpencer.algebraMap_mem_sections {m : ℕ} :
    algebraMap F E u ∈ sections (m • canonicalDivisor K (algebraMap F E x)) ↔
      u ∈ sections (m • canonicalDivisor K x) := by
  have e (w : Place K E) := canonicalDivisor_map (IsScalarTower.toAlgHom K F E) hx w
  simp only [h, Nat.cast_one, one_mul, add_left_inj, IsScalarTower.coe_toAlgHom'] at e
  rw [mem_sections, mem_sections, (Place.comap_surjective (IsScalarTower.toAlgHom K F E)).forall]
  simp [Place.ord_algebraMap_eq_mul, h, e]

theorem kodairaSpencer_algebraMap (hu : u ∈ sections (2 • canonicalDivisor K x)) :
    kodairaSpencer δ (algebraMap F E x) (algebraMap F E u) = Module.finrank F E * kodairaSpencer δ x u := by
  have := charZero_of_injective_algebraMap (algebraMap K E).injective
  let φ := IsScalarTower.toAlgHom K F E
  choose D hD using fun v : Place K F => exists_isLiftAt δ v
  have (w : Place K E) : ∃ D', IsLiftAt δ w D' ∧ D' (algebraMap F E x) = algebraMap F E (D (w.comap φ) x) := by
    obtain ⟨D', hD'⟩ := exists_derivation_extension (algebraMap F E).injective
      ((algebraMap F E : F →+ E).comp (D (w.comap φ))) (by simp [add_comm, mul_comm])
    obtain ⟨t, ht⟩ := (w.comap φ).exists_ord_eq_one
    refine ⟨D', .of_mem (t := algebraMap F E t) (fun a => ?_) (by rw [w.ord_algebraMap_eq_mul, h, ht]; rfl) ?_, hD' x⟩
    · simp only [IsScalarTower.algebraMap_apply K F E, hD']
      exact congrArg (algebraMap F E) ((hD _).map_const a)
    · rw [hD']
      exact (hD (w.comap φ)).mem t ((w.comap φ).ord_nonneg_iff.1 (by omega))
  choose D' hD' e using this
  have hf := finite_support hD x u
  rw [kodairaSpencer_eq ((algebraMap_mem_sections h hx).2 hu) hD', kodairaSpencer_eq hu hD]
  set r := fun v : Place K F => v.residue x (D v x * u)
  have e' (w : Place K E) : w.residue (algebraMap F E x) (D' w (algebraMap F E x) * algebraMap F E u) = r (w.comap φ) := by
    rw [e, ← map_mul]
    exact (Place.residue_map φ w _ _).trans (by rw [h, Nat.cast_one, one_mul])
  classical
  rw [finsum_congr e', finsum_eq_sum r hf, Finset.mul_sum, finsum_eq_sum_of_support_subset _
    (s := hf.toFinset.biUnion fun v => (v.finite_fibre φ).toFinset)
    fun w hw => Finset.mem_biUnion.2 ⟨w.comap φ, hf.mem_toFinset.2 hw, by simp⟩, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [← sum_ramificationIndex (E := E) v, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun w hw => by rw [h, Nat.cast_one, one_mul, show w.comap φ = v by simpa using hw]
  · exact fun v _ v' _ hv => Finset.disjoint_left.2 fun w h₁ h₂ => hv (by simp at h₁ h₂; rw [← h₁, h₂])

end unramified

variable [Field k'] [Field K'] [Algebra k' K'] [IsAlgClosed K'] [CharZero K'] [Field F'] [Algebra K' F']
  [IsFunctionField K' F'] {σ : K ≃+* K'} {ε : F ≃+* F'} (hε : ∀ c, ε (algebraMap K F c) = algebraMap K' F' (σ c))
include hε

end MainClauses.AnabelianReciprocity.Forms.Moduli
