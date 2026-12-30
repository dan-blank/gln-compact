import AbelianVarieties.EllipticCurves.ExtensionFieldPoints

namespace Map
open Polynomial IsLocalRing IntermediateField

section
variable {F Ω Γ : Type*} [Field F] [Field Ω] [Algebra F Ω] [LinearOrderedCommGroupWithZero Γ]
  (w : Valuation Ω Γ)

lemma exists_primitive {g : Polynomial Ω} (g0 : g ≠ 0) : ∃ (j : ℕ) (G : w.valuationSubring[X]),
    g.coeff j ≠ 0 ∧ G.map (algebraMap _ Ω) = g * C (g.coeff j)⁻¹ ∧ G.natDegree = g.natDegree ∧
      G.map (residue _) ≠ 0 := by
  obtain ⟨j, hj, hmax⟩ := g.support.exists_max_image (fun i => w (g.coeff i))
    (support_nonempty.2 g0)
  have c0 := mem_support_iff.1 hj
  obtain ⟨G, hG, hd⟩ := exists_degree_eq_of_mem_lifts (f := algebraMap w.valuationSubring Ω)
    (p := g * C (g.coeff j)⁻¹) <| by
    refine (lifts_iff_coeff_lifts _).2 fun i => ?_
    rw [coeff_mul_C]
    refine ⟨⟨_, show w (_ * _) ≤ 1 from ?_⟩, rfl⟩
    by_cases h : i ∈ g.support
    · simpa [mul_inv_le_iff₀, pos_iff_ne_zero, c0] using hmax i h
    · simp [notMem_support_iff.1 h]
  refine ⟨j, G, c0, hG, (natDegree_eq_of_degree_eq hd).trans (natDegree_mul_C (inv_ne_zero c0)),
    fun h => ?_⟩
  have e : G.coeff j = 1 := Subtype.ext <| by simpa [c0] using congrArg (coeff · j) hG
  simpa [e] using congrArg (coeff · j) h

variable (F) in
def IsMaxUnram : Prop := ∀ θ, IsIntegral F θ →
  (∀ G : (w.comap (algebraMap F Ω)).valuationSubring[X], G.map (residue _) ≠ 0 →
    G.natDegree < (minpoly F θ).natDegree → ∃ k, w (aeval θ G) = w (algebraMap F Ω k)) →
  θ ∈ (algebraMap F Ω).range

lemma exists_pow_eq_val [Algebra.IsAlgebraic F Ω] {x : Ω} (hx : x ≠ 0) :
    ∃ m ≠ 0, ∃ a, w x ^ m = w (algebraMap F Ω a) := by
  by_contra! H
  obtain ⟨g, g0, hg⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F) x
  have ne {i j} (hj : j ∈ g.support) (h : i < j) : w (g.coeff i • x ^ i) ≠ w (g.coeff j • x ^ j) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
    refine fun e => H (m + 1) m.succ_ne_zero (g.coeff i / g.coeff (i + m + 1)) ?_
    rw [map_div₀, map_div₀, eq_div_iff (by simpa using hj)]
    refine mul_right_cancel₀ (b := w x ^ i) (by simpa [hx]) ?_
    simpa [Algebra.smul_def, pow_add, mul_comm, mul_left_comm, mul_assoc] using e.symm
  obtain ⟨j, hj, hmax⟩ := g.support.exists_max_image (fun i => w (g.coeff i • x ^ i))
    (support_nonempty.2 g0)
  have := w.map_sum_eq_of_lt hj fun i hi => have ⟨hi, hij⟩ := Finset.mem_sdiff.1 hi
    (hmax i hi).lt_of_ne ((lt_or_gt_of_ne (by simpa using hij)).elim (ne hj) fun h => (ne hi h).symm)
  rw [aeval_def, eval₂_eq_sum, sum_def] at hg
  simp only [Algebra.smul_def, hg] at this
  simpa [hx, mem_support_iff.1 hj] using this.symm

variable {w}

lemma aeval_le_one {θ : Ω} (hθ : w θ ≤ 1) (G : (w.comap (algebraMap F Ω)).valuationSubring[X]) :
    w (aeval θ G) ≤ 1 := by
  rw [aeval_eq_sum_range]
  exact w.map_sum_le fun i _ => by
    simpa [Algebra.smul_def] using! mul_le_one' (G.coeff i).2 (pow_le_one' hθ i)

lemma aeval_sub_lt {θ : Ω} {a : (w.comap (algebraMap F Ω)).valuationSubring}
    (h : w (θ - algebraMap _ Ω a) < 1) (G : (w.comap (algebraMap F Ω)).valuationSubring[X]) :
    w (aeval θ G - algebraMap _ Ω (G.eval a)) < 1 := by
  obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (p := G) (a := a)
  convert small_mul w h (aeval_le_one (θ := θ) (sub_add_cancel θ _ ▸ w.map_add_le h.le a.2) q) using 2
  simpa using congrArg (aeval θ) hq

variable [IsAlgClosed Ω]

lemma exists_root_near {R : Type*} [CommRing R] [Algebra R Ω] {f : R[X]} (hf : f.Monic) {x : Ω}
    (h : w (aeval x f) < 1) : ∃ θ, aeval θ f = 0 ∧ w (θ - x) < 1 := by
  by_contra! h'
  rw [← eval_map_algebraMap, (IsAlgClosed.splits _).eq_prod_roots_of_monic (hf.map _),
    eval_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map] at h
  refine h.not_ge (Multiset.one_le_prod_of_one_le fun y hy => ?_)
  obtain ⟨θ, hθ, rfl⟩ := Multiset.mem_map.1 hy
  simpa [w.map_sub_swap x] using h' θ (mem_aroots'.1 hθ).2

variable (hmax : IsMaxUnram F w) [Algebra.IsAlgebraic F Ω]
include hmax

theorem IsMaxUnram.exists_sub_lt {x : Ω} (hx : w x ≤ 1) : ∃ a, w (x - algebraMap F Ω a) < 1 := by
  set O := (w.comap (algebraMap F Ω)).valuationSubring
  let φ : O →+* w.valuationSubring := (algebraMap F Ω).restrict _ _ fun _ h => h
  letI : Algebra (ResidueField O) (ResidueField w.valuationSubring) := RingHom.toAlgebra <|
    Ideal.Quotient.lift _ ((residue _).comp φ) fun a ha => (residue_eq_zero_iff _).2 <|
      (Valuation.mem_maximalIdeal_iff _ _).2 ((Valuation.mem_maximalIdeal_iff F _).1 ha)
  have key (Q : O[X]) (θ : w.valuationSubring) :
      aeval (residue _ θ) (Q.map (residue O)) = 0 ↔ w (aeval θ.1 Q) < 1 := by
    rw [aeval_def, eval₂_map, ← show (Q.eval₂ φ θ).1 = aeval θ.1 Q from
      hom_eval₂ Q φ w.valuationSubring.subtype _, ← Valuation.mem_maximalIdeal_iff, ← residue_eq_zero_iff,
      hom_eval₂]
    rfl
  have hi : IsIntegral (ResidueField O) (residue w.valuationSubring ⟨x, hx⟩) := by
    obtain ⟨g, g0, hg⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F) x
    obtain ⟨j, G, -, hG, -, G0⟩ := exists_primitive (w.comap (algebraMap F Ω)) g0
    refine IsAlgebraic.isIntegral ⟨_, G0, (key ..).2 ?_⟩
    rw [← aeval_map_algebraMap F, hG]
    simp [hg]
  obtain ⟨P, hP, hd, Pm⟩ := lifts_and_natDegree_eq_and_monic
    (mem_lifts_of_surjective residue_surjective _) (minpoly.monic hi)
  obtain ⟨θ, hθ, h⟩ := exists_root_near Pm ((key P ⟨x, hx⟩).1 (hP ▸ minpoly.aeval _ _))
  let t : w.valuationSubring := ⟨θ, sub_add_cancel θ x ▸ add_mem h.le hx⟩
  have e : residue _ t = residue _ ⟨x, hx⟩ :=
    Ideal.Quotient.eq.2 ((Valuation.mem_maximalIdeal_iff _ _).2 h)
  obtain ⟨a, rfl⟩ := hmax θ (Algebra.IsIntegral.isIntegral θ) fun G G0 hg => ⟨1, by
    rw [map_one, map_one]
    refine le_antisymm (aeval_le_one t.2 G) (not_lt.1 fun h => hg.not_ge ?_)
    refine (natDegree_le_natDegree (minpoly.min F θ (Pm.map (algebraMap O F))
      (by rwa [aeval_map_algebraMap]))).trans ?_
    rw [Pm.natDegree_map, hd]
    exact (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ G0
      (e ▸ (key G t).2 h))).trans natDegree_map_le⟩
  exact ⟨a, by rwa [w.map_sub_swap]⟩

theorem IsMaxUnram.isAlgClosed :
    IsAlgClosed (ResidueField (w.comap (algebraMap F Ω)).valuationSubring) := by
  set O := (w.comap (algebraMap F Ω)).valuationSubring
  refine .of_exists_root _ fun p pm hp => ?_
  obtain ⟨P, rfl, -, Pm⟩ := lifts_and_natDegree_eq_and_monic
    (mem_lifts_of_surjective residue_surjective p) pm
  obtain ⟨θ, hθ⟩ := IsAlgClosed.exists_aeval_eq_zero Ω P (by
    rw [← Pm.degree_map (residue O)]
    exact (degree_pos_of_irreducible hp).ne')
  let φ : O →+* w.valuationSubring := (algebraMap F Ω).restrict _ _ fun _ h => h
  have t : w θ ≤ 1 := (Valuation.valuationSubring.integers w).mem_of_integral
    ⟨P.map φ, Pm.map _, by rwa [eval₂_map]⟩
  obtain ⟨a, ha⟩ := hmax.exists_sub_lt t
  let b : O := ⟨a, by simpa using! w.map_sub_le t ha.le⟩
  refine ⟨residue O b, ?_⟩
  rw [eval_map_apply, residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  simpa [hθ] using! aeval_sub_lt (a := b) ha P

end

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {π : R}
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

end Map
