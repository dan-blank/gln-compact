import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFieldSteps
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part07

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup Multiplicative Polynomial FinitelyGeneratedFields Topology
variable {p : ℕ} [hp : Fact p.Prime]
theorem l3_end {k : Type} [CommRing k] [IsDomain k] [CharP k p] (f : k →+* k) {x : k} {m : ℕ} (m0 : 0 < m) (h : x ^ p ^ m = x) : ∃ i, f x = x ^ p ^ i := by
  let P : k[X] := ∏ i ∈ Finset.range m, (X - C (x ^ p ^ i))
  have a : P.map (frobenius k p) = P := by
    refine mul_right_cancel₀ (X_sub_C_ne_zero x) ?_
    have := (Finset.prod_range_succ' (fun i => X - C (x ^ p ^ i)) m).symm.trans (Finset.prod_range_succ _ m)
    rw [h, pow_zero, pow_one] at this
    rw [← this, Polynomial.map_prod]
    simp only [Polynomial.map_sub, map_X, map_C, frobenius_def, pow_succ, pow_mul]
  have b : P.map f = P := Polynomial.ext fun i => by
    have e : P.coeff i ^ p = P.coeff i := (coeff_map (frobenius k p) i).symm.trans (congrArg (coeff · i) a)
    obtain ⟨n, hn⟩ := (mem_bot_iff_intCast p (FractionRing k)).1 ((Subfield.mem_bot_iff_pow_eq_self _ p (x := algebraMap k _ (P.coeff i))).2 (by rw [← map_pow, e]))
    rw [← map_intCast (algebraMap k (FractionRing k))] at hn
    rw [coeff_map, ← IsFractionRing.injective k _ hn, map_intCast]
  have c : P.eval (f x) = 0 := by
    rw [← b, eval_map_apply, eval_prod, Finset.prod_eq_zero (Finset.mem_range.2 m0) (by simp), map_zero]
  rw [eval_prod, Finset.prod_eq_zero_iff] at c
  obtain ⟨i, -, e⟩ := c
  exact ⟨i, by simpa [sub_eq_zero] using e⟩
theorem norm_eq_one_of_pow_eq_one₃ {z : Qb p} {n : ℕ} (d : ¬ p ∣ n) (h : z ^ n = 1) : ‖z‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg z) fun o : n = 0 => d (o ▸ dvd_zero p)).1 (by rw [← norm_pow, h, norm_one])
theorem l3_pos {m : ℕ} (m0 : 0 < m) : p ^ m - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Nat.one_lt_pow m0.ne' hp.out.one_lt)
theorem not_dvd_pow_sub_one₂ {m : ℕ} (m0 : 0 < m) : ¬ p ∣ p ^ m - 1 := fun o =>
  hp.out.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_sub_iff_right (Nat.one_le_pow _ _ hp.out.pos) (dvd_pow_self p m0.ne')).1 o))
theorem l3_mu {n : ℕ} (n0 : n ≠ 0) : ∃ ζ : Qb p, IsPrimitiveRoot ζ n ∧ ∀ g, g ∈ RootsOfUnityFixer p n ↔ g ζ = ζ := by
  have : NeZero n := ⟨n0⟩
  obtain ⟨ζ, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) n
  refine ⟨ζ, h, fun g => (mem_fixingSubgroup_iff _).trans ⟨fun o => o ζ h.pow_eq_one, fun o z e => ?_⟩⟩
  obtain ⟨i, -, rfl⟩ := h.eq_pow_of_pow_eq_one e
  exact (map_pow g ζ i).trans (by rw [o])
theorem l3_op {n : ℕ} (n0 : n ≠ 0) : IsOpen (RootsOfUnityFixer p n : Set (G0 p)) := by
  obtain ⟨ζ, -, h⟩ := l3_mu (p := p) n0
  exact Subgroup.isOpen_mono (H₁ := MulAction.stabilizer _ ζ) (fun g => (h g).2) (stabilizer_isOpen_of_isIntegral ζ)
theorem l3_le {n m : ℕ} (h : n ∣ m) : RootsOfUnityFixer p m ≤ RootsOfUnityFixer p n := fixingSubgroup_antitone _ _ fun z (e : z ^ n = 1) => by
  obtain ⟨c, rfl⟩ := h
  exact (pow_mul z n c).trans (by rw [e, one_pow])
theorem exists_rootsOfUnityFixer_subset {U : Set (G0 p)} (o : IsOpen U) (h : (PadicInertiaSubgroup₂ p : Set (G0 p)) ⊆ U) : ∃ m > 0, (RootsOfUnityFixer p (p ^ m - 1) : Set (G0 p)) ⊆ U := by
  refine (CompatibilityTheory.exists_subset_nhds_of_compactSpace (V := fun k : ℕ => (RootsOfUnityFixer p (p ^ k.factorial - 1) : Set (G0 p))) (U := U)
    (Antitone.directed_ge fun a b l => l3_le (Nat.pow_sub_one_dvd_pow_sub_one _ (Nat.factorial_dvd_factorial l)))
    (fun k => Subgroup.isClosed_of_isOpen _ (l3_op (l3_pos k.factorial_pos))) fun g m => o.mem_nhds (h ((mem_fixingSubgroup_iff _).2 ?_))).elim fun k e => ⟨_, k.factorial_pos, e⟩
  rintro z ⟨n, d, e⟩
  have t := Nat.totient_pos.2 (Nat.pos_of_ne_zero fun o : n = 0 => d (o ▸ dvd_zero p))
  refine (mem_fixingSubgroup_iff _).1 (l3_le (((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp.out.pos)).1 (Nat.ModEq.pow_totient ((Nat.Prime.coprime_iff_not_dvd hp.out).2 d)).symm).trans
    (Nat.pow_sub_one_dvd_pow_sub_one _ (Nat.dvd_factorial t le_rfl))) (Set.mem_iInter.1 m n.totient)) z e
section
variable (l : L1)
include l
theorem l3_eq {z : Qb p} {n : ℕ} (d : ¬ p ∣ n) (h : z ^ n = 1) {g : G0 p} {i : ℕ} (e : ‖g z - z ^ i‖ < 1) : g z = z ^ i :=
  have a : g z ^ n = 1 := by rw [← map_pow, h, map_one]
  ((l p).2.1 (g z) (norm_eq_one_of_pow_eq_one₃ d a)).unique ⟨⟨n, d, a⟩, by simp⟩ ⟨⟨n, d, by rw [← pow_mul, mul_comm, pow_mul, h, one_pow]⟩, e⟩
variable {σ : G0 p} (s : ∀ z, ‖z‖ ≤ 1 → ‖σ z - z ^ p‖ < 1) {m : ℕ} (m0 : 0 < m)
include s m0
theorem l3_B (g : G0 p) : ∃ i : ℕ, g⁻¹ * σ ^ i ∈ RootsOfUnityFixer p (p ^ m - 1) := by
  obtain ⟨ζ, z, h⟩ := l3_mu (p := p) (l3_pos (p := p) m0)
  have u := (norm_eq_one_of_pow_eq_one₃ (not_dvd_pow_sub_one₂ m0) z.pow_eq_one).le
  obtain ⟨i, e⟩ := l3_end (p := p) (Ideal.quotientMap (padicAlgClOpenUnitBall p) (MulSemiringAction.toRingHom _ (padicAlgClUnitBall p) g) (I := padicAlgClOpenUnitBall p) fun y o => (norm_algEquiv_padicAlgCl p g y.1).trans_lt o)
    (x := Ideal.Quotient.mk _ ⟨ζ, u⟩) m0 (by
      rw [← map_pow]
      refine congrArg _ (Subtype.ext ?_)
      show ζ ^ p ^ m = ζ
      rw [← pow_sub_one_mul (pow_pos hp.out.pos m).ne' ζ, z.pow_eq_one, one_mul])
  replace e : ‖g ζ - ζ ^ p ^ i‖ < 1 := Ideal.Quotient.eq.1 (e.trans (map_pow _ _ _).symm)
  refine ⟨i, (h _).2 ?_⟩
  rw [AlgEquiv.mul_apply, l3_eq l (not_dvd_pow_sub_one₂ m0) z.pow_eq_one (norm_frobenius_pow_sub_lt_one p σ s i ζ u), ← l3_eq l (not_dvd_pow_sub_one₂ m0) z.pow_eq_one (g := g) e]
  exact g.symm_apply_apply ζ
end
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
