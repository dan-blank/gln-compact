import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part07
import ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.CurveTowers.R
open IntermediateField Polynomial
open AbsoluteGrothendieck.L0 (Qb)
section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {τ : Ω ≃ₐ[K] Ω} {ω x D : Ω} {d : ℕ}
theorem cl_it {c : Ω} (f : τ c = c) (e : τ x = c * x) (i : ℕ) : (τ ^ i) x = c ^ i * x := by
  induction i with
  | zero => simp
  | succ i h => rw [pow_succ', AlgEquiv.mul_apply, h, map_mul, map_pow, f, e]; ring
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem chapter18_lemma4 (pr : IsPrimitiveRoot ω d) {F₁ F₂ : IntermediateField K Ω} [FiniteDimensional K F₂] (d0 : d ≠ 0) (le : F₁ ≤ F₂) (fr : Module.finrank K F₂ = Module.finrank K F₁ * d) (h : ∀ a ∈ F₁, τ a = a) (f : τ ω = ω) (e : τ D = ω * D) (m : D ∈ F₂) (o : D ≠ 0) :
    ∀ a ∈ F₂, τ a = a → a ∈ F₁ := by
  classical
  let L := F₂ ⊓ fixedField (Subgroup.zpowers τ)
  have k : ∀ a, τ a = a → a ∈ fixedField (Subgroup.zpowers τ) := fun a b => (mem_fixedField_iff _ _).2 fun g c => (Subgroup.zpowers_le (H := MulAction.stabilizer _ a)).2 b c
  have : FiniteDimensional K L := FiniteDimensional.of_injective (inclusion (inf_le_left : L ≤ F₂)).toLinearMap (inclusion_injective inf_le_left)
  have i : IsIntegral L D := ((IsIntegral.of_finite K (⟨D, m⟩ : F₂)).map F₂.val).tower_top
  have c : d ≤ (minpoly L D).natDegree := by
    rw [← natDegree_map (algebraMap L Ω), ← Finset.card_range d, ← Finset.card_image_of_injOn (f := fun i => ω ^ i * D) fun a b c g q => pr.pow_inj (by simpa using b) (by simpa using g) (mul_right_cancel₀ o q)]
    refine card_le_degree_of_subset_roots fun z q => ?_
    obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_def.2 q)
    let s : Ω →ₐ[L] Ω := { (τ ^ n).toRingHom with commutes' := fun a => (mem_fixedField_iff _ _).1 a.2.2 _ (Subgroup.npow_mem_zpowers τ n) }
    rw [mem_roots (map_ne_zero (minpoly.ne_zero i)), IsRoot, eval_map_algebraMap, ← cl_it f e]
    exact minpoly.aeval_algHom L s D
  have b : Module.finrank K (L⟮D⟯.restrictScalars K) ≤ Module.finrank K F₂ := finrank_le_of_le_right (by
    rw [restrictScalars_adjoin, adjoin_le_iff]
    exact Set.union_subset (fun a q => q.1) (by simpa))
  change Module.finrank K L⟮D⟯ ≤ _ at b
  have := Module.Free.of_divisionRing L L⟮D⟯
  rw [← Module.finrank_mul_finrank K L L⟮D⟯, adjoin.finrank i, fr] at b
  exact fun a q t => (eq_of_le_of_finrank_le (show F₁ ≤ L from fun a q => ⟨le q, k a (h a q)⟩) (Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ c).trans b) d0.bot_lt)).ge ⟨q, k a t⟩
end
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (Qb p)} (τ : Qb p ≃ₐ[K] Qb p) (ω : Qb p) (d j : ℕ)
def clB : Qb p →+ Qb p := .mk' (fun x => (d : Qb p)⁻¹ * ∑ i ∈ Finset.range d, ω⁻¹ ^ (j * i) * (τ ^ i) x) fun x y => by simp [mul_add, Finset.sum_add_distrib]
variable {τ ω d} {x D : Qb p} {r : ℝ} {m : ℕ}
variable (pr : IsPrimitiveRoot ω d) (nd : ¬ p ∣ d)
include pr nd
theorem chapter18_lemma3 (h : ValuationAtLeast₂ x r) : ValuationAtLeast₂ (clB τ ω d j x) r := by
  have : HasValuationEq ω 0 := hasValuationEq_of_pow (n := d) (by rintro rfl; simp at nd) (by simp [pr.pow_eq_one, HasValuationEq])
  exact cl_mono (cl_mul (cl_inv (hasValuationEq_natCast_zero_of_not_dvd nd)).le (cl_sum fun i _ => cl_mono (cl_mul (cl_pow (cl_inv this).le _) (valuation_ge_map_automorphism _ h)) (show r ≤ _ by simp))) (by simp)
theorem chapter18_lemma1 (f : τ ω = ω) (e : τ x = ω ^ m * x) : clB τ ω d j x = if m ≡ j [MOD d] then x else 0 := by
  have d0 : d ≠ 0 := by rintro rfl; simp at nd
  have o := pow_ne_zero j (pr.ne_zero d0)
  have k : ω ^ m / ω ^ j = 1 ↔ m ≡ j [MOD d] := by rw [div_eq_one_iff_eq o, (pr.isOfFinOrder d0).pow_eq_pow_iff_modEq, ← pr.eq_orderOf]
  have : clB τ ω d j x = (d : Qb p)⁻¹ * (∑ i ∈ Finset.range d, (ω ^ m / ω ^ j) ^ i) * x := by
    rw [mul_assoc, Finset.sum_mul]
    refine congrArg ((d : Qb p)⁻¹ * ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [cl_it (by rw [map_pow, f]) e, pow_mul, inv_pow, div_eq_inv_mul, mul_pow, mul_assoc]
  rw [this]
  split_ifs with h
  · simp [k.2 h, d0]
  · rw [geom_sum_eq (mt k.1 h), div_pow, pow_right_comm, pow_right_comm ω j, pr.pow_eq_one]; simp
theorem chapter18_lemma2 (f : τ ω = ω) (e : τ D = ω * D) {G : (Qb p)[X]} (g : ∀ i, τ (G.coeff i) = G.coeff i) (h : ∀ m, m ≡ j [MOD d] → ValuationAtLeast₂ (G.coeff m * D ^ m) r) : ValuationAtLeast₂ (clB τ ω d j (G.eval D)) r := by
  rw [eval_eq_sum_range, map_sum]
  refine cl_sum fun m _ => ?_
  rw [chapter18_lemma1 j pr nd f (m := m) (by rw [map_mul, g, map_pow, e]; ring)]
  split_ifs with k
  exacts [h m k, cl_z r]
omit pr nd
theorem cl_df (t : ∀ a, PadicElementCondition a → a ∈ K) (σ : Qb p ≃ₐ[K] Qb p) {y z : Qb p} {s : ℝ} (u : ValuationAtLeast₂ y s) (v : ValuationAtLeast₂ z s) (l : 0 < 1 + p * s) (h : ‖(y ^ p - y) - (z ^ p - z)‖ < 1) : ‖σ (y - z) - (y - z)‖ < 1 := by
  have := IsUltrametricDist.norm_add_le_max ((y ^ p - y) - (z ^ p - z)) (-((y - z + z) ^ p ^ 1 - (y - z) ^ p ^ 1 - z ^ p ^ 1))
  refine cl_fix σ t (lt_of_eq_of_lt (congrArg _ ?_) (this.trans_lt (max_lt h (norm_lt_one_of_valuation_ge_pos (cl_neg (Vg_add_pow_pow_sub (cl_sub u v) v 1)) (by simpa)))))
  simp only [pow_one, sub_add_cancel]; ring
end ProPGrothendieck.CurveTowers.R
