import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part06
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.U.V ProPGrothendieck.CurveTowers.U.W Multiplicative Finset
open ProPGrothendieck.CurveTowers.A.P (Su)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
theorem exists_kummer_generator_fx {Q : Type} [Group Q] [TopologicalSpace Q] (T : BranchedGaloisCover (Qb p) Q) (U U' : Subgroup Q) {y : T.KK} (y0 : y ≠ 0) (h : ∀ d ∈ U, ∃ c : Qb p, c ^ p = 1 ∧ T.af d y = c • y)
    (h' : ∀ d, d ∈ U' ↔ d ∈ U ∧ T.af d y = y) : U' = U ∨ ∃ (ζ : Qb p) (σ : Q), IsPrimitiveRoot ζ p ∧ σ ∈ U ∧ T.af σ y = ζ • y ∧ y ^ p ∈ fx (Qb p) T.af U ∧ fx (Qb p) T.af U' = (fx (Qb p) T.af U)⟮y⟯.restrictScalars (Qb p) := by
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  have l : ∀ d (c : Qb p) x, T.af d (c • x) = c • T.af d x := fun d c x => by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, (tower_mem_fixedField_top_iff T _).1 (IntermediateField.algebraMap_mem _ c)]
  have mu : ∀ d d' x, T.af (d * d') x = T.af d (T.af d' x) := fun d d' x => by rw [map_mul]; rfl
  refine or_iff_not_imp_left.2 fun ne => ?_
  obtain ⟨σ, s1, s2⟩ := SetLike.exists_of_lt (lt_of_le_of_ne (fun d m => ((h' d).1 m).1 : U' ≤ U) ne)
  obtain ⟨ζ, z1, z2⟩ := h σ s1
  have hζ : IsPrimitiveRoot ζ p := by
    have := IsPrimitiveRoot.orderOf ζ
    rwa [orderOf_eq_prime z1 fun o => s2 ((h' σ).2 ⟨s1, by rw [z2, o, one_smul]⟩)] at this
  have pw : ∀ i, T.af (σ ^ i) y = ζ ^ i • y := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, mu, z2, l, ih, smul_smul, pow_succ']
  have nm : ∀ d ∈ U', ∀ g ∈ U, g⁻¹ * (d * g) ∈ U' := fun d m g o => by
    obtain ⟨c, -, e⟩ := h g o
    exact (h' _).2 ⟨mul_mem (inv_mem o) (mul_mem ((h' d).1 m).1 o), by rw [mu, mu, e, l, ((h' d).1 m).2, ← e, ← mu, inv_mul_cancel, map_one]; rfl⟩
  have tr : ∀ w ∈ fx (Qb p) T.af U', ∑ i ∈ range p, T.af (σ ^ i) w ∈ fx (Qb p) T.af U := fun w m => by
    rw [tower_mem_fixedField_iff] at m ⊢
    have a1 : T.af σ (∑ i ∈ range p, T.af (σ ^ i) w) = ∑ i ∈ range p, T.af (σ ^ i) w := by
      have := sum_range_succ (fun i => T.af (σ ^ i) w) p
      rw [sum_range_succ', m (σ ^ p) ((h' _).2 ⟨pow_mem s1 _, by rw [pw, z1, one_smul]⟩), pow_zero, m 1 U'.one_mem, add_left_inj] at this
      rw [map_sum, ← this]
      simp only [← mu, pow_succ']
    intro d o
    obtain ⟨c, c1, c2⟩ := h d o
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one c1
    have a2 : (σ ^ i)⁻¹ * d ∈ U' := (h' _).2 ⟨mul_mem (inv_mem (pow_mem s1 _)) o, by rw [mu, c2, ← pw, ← mu, inv_mul_cancel, map_one]; rfl⟩
    rw [← mul_inv_cancel_left (σ ^ i) d, mu, map_sum, sum_congr rfl (g := fun k => T.af (σ ^ k) w) fun k _ => by
      rw [← mu, ← mul_inv_cancel_left (σ ^ k) (_ * σ ^ k), mu, m _ (nm _ a2 _ (pow_mem s1 _))]]
    clear a2 c1 c2
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, mu, a1, ih]
  have yU : y ∈ fx (Qb p) T.af U' := (tower_mem_fixedField_iff T _ _).2 fun d m => ((h' d).1 m).2
  have le : fx (Qb p) T.af U ≤ fx (Qb p) T.af U' := fun x m => (tower_mem_fixedField_iff T _ _).2 fun d o => (tower_mem_fixedField_iff T _ _).1 m d ((h' d).1 o).1
  refine ⟨ζ, σ, hζ, s1, z2, (tower_mem_fixedField_iff T _ _).2 fun d o => ?_, le_antisymm (fun x m => ?_) fun x m => (adjoin_simple_le_iff (K := extendScalars le)).2 yU m⟩
  · obtain ⟨c, c1, c2⟩ := h d o
    rw [map_pow, c2, _root_.smul_pow, c1, one_smul]
  have : x = (p : T.KK)⁻¹ * ∑ k ∈ range p, (∑ i ∈ range p, T.af (σ ^ i) (x * y ^ k)) / y ^ k := by
    have : ∀ k i, T.af (σ ^ i) (x * y ^ k) / y ^ k = (ζ ^ i) ^ k • T.af (σ ^ i) x := fun k i => by
      rw [map_mul, map_pow (T.af (σ ^ i)), pw, _root_.smul_pow, mul_smul_comm, ← smul_mul_assoc, mul_div_cancel_right₀ _ (pow_ne_zero _ y0)]
    simp only [sum_div, this]
    rw [sum_comm, sum_eq_single 0]
    · simp [hp.out.ne_zero]
    · intro i hi hi0
      rw [← sum_smul, (hζ.pow_of_coprime i (Nat.coprime_of_lt_prime hi0 (mem_range.1 hi) hp.out).symm).geom_sum_eq_zero hp.out.one_lt, zero_smul]
    · intro h; exact absurd (mem_range.2 hp.out.pos) h
  rw [this]
  exact mul_mem (inv_mem (_root_.natCast_mem _ _)) (sum_mem fun k _ => div_mem ((fx (Qb p) T.af U)⟮y⟯.algebraMap_mem ⟨_, tr _ (mul_mem m (pow_mem yU k))⟩) (pow_mem (mem_adjoin_simple_self (fx (Qb p) T.af U) y) k))

end ProPGrothendieck.CurveTowers.U
