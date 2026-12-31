import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part09
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.KummerCoveringDisc.RootOfUnityNorm

noncomputable section
namespace ProPGrothendieck.CurveTowers.O
open Polynomial
open scoped PowerSeries
open AbsoluteGrothendieck.L0 (Qb)
section
variable {k : Type} [Field k] {p : ℕ}
theorem eq_zero_of_artinSchreier_rational_solution (hp : p.Prime) (p2 : p ≠ 2) {P Q : k[X]} {c : k} (Q0 : Q ≠ 0) (h : P ^ p - P * Q ^ (p - 1) = C c * X ^ 2 * Q ^ p) : c = 0 := by
  by_contra c0
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  have n0 : 0 < n := by have := hp.two_le; omega
  have d := congrArg natDegree h
  rw [natDegree_mul (by simpa using c0) (pow_ne_zero _ Q0), natDegree_C_mul_X_pow _ _ c0, natDegree_pow, Nat.add_sub_cancel] at d
  have e : (P * Q ^ n).natDegree ≤ P.natDegree + n * Q.natDegree := natDegree_mul_le.trans (by rw [natDegree_pow])
  rcases le_or_gt P.natDegree Q.natDegree with l | l
  · have := natDegree_sub_le (P ^ (n + 1)) (P * Q ^ n)
    rw [d, natDegree_pow, le_max_iff] at this
    rcases this with o | o <;> nlinarith
  · rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_pow]; nlinarith), natDegree_pow] at d
    have : n + 1 ∣ 2 := (Nat.dvd_add_left (Dvd.intro _ rfl)).1 (d ▸ Dvd.intro _ rfl)
    exact p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
theorem eq_zero_of_sum_mul_artinSchreier_root_pow [hp : Fact p.Prime] [CharP k p] (p2 : p ≠ 2) {W : k⟦X⟧} (hW : W ^ p - W = .X ^ 2) (P : Fin p → k[X]) (h : ∑ i, (P i : k⟦X⟧) * W ^ i.1 = 0) : P = 0 := by
  classical
  by_contra P0
  have am : ∀ a : k[X], algebraMap k[X] k⟦X⟧ a = a := fun a => by simp [PowerSeries.algebraMap_apply']
  have : FaithfulSMul k[X] k⟦X⟧ := (faithfulSMul_iff_algebraMap_injective _ _).2 fun a b e => Polynomial.coe_injective k (by rw [← am, ← am, e])
  have mo : (X ^ p - (X + C (X ^ 2)) : k[X][X]).Monic := monic_X_pow_sub (by rw [degree_X_add_C]; exact_mod_cast hp.1.one_lt)
  have ev : aeval W (X ^ p - (X + C (X ^ 2)) : k[X][X]) = 0 := by
    simp only [map_sub, map_add, map_pow, aeval_X, aeval_C, am, Polynomial.coe_X]; linear_combination hW
  have i : IsIntegral k[X] W := ⟨_, mo, ev⟩
  have d1 := minpoly.isIntegrallyClosed_dvd i ev
  have R0 : ofFn p P ≠ 0 := fun e => P0 (injective_ofFn p (by simpa using e))
  have d2 : minpoly k[X] W ∣ ofFn p P := minpoly.isIntegrallyClosed_dvd i (by
    rw [ofFn_eq_sum_monomial, map_sum]
    simpa [am] using h)
  have l : (minpoly k[X] W).natDegree < p := (natDegree_le_of_dvd d2 R0).trans_lt (ofFn_natDegree_lt hp.1.pos P)
  have l0 := minpoly.natDegree_pos i
  have m := minpoly.monic i
  generalize minpoly k[X] W = Q at *
  let E := AlgebraicClosure (FractionRing k[X])
  have ij : Function.Injective (algebraMap k[X] E) := by
    rw [IsScalarTower.algebraMap_eq k[X] (FractionRing k[X]) E]
    exact (algebraMap (FractionRing k[X]) E).injective.comp (IsFractionRing.injective _ _)
  have : CharP E p := charP_of_injective_algebraMap' k p
  have sp := IsAlgClosed.splits (Q.map (algebraMap k[X] E))
  have nc := sp.nextCoeff_eq_neg_sum_roots_of_monic (m.map _)
  have cd := sp.natDegree_eq_card_roots
  rw [nextCoeff_map ij] at nc
  rw [natDegree_map_eq_of_injective ij] at cd
  have rt : ∀ x ∈ (Q.map (algebraMap k[X] E)).roots, frobenius E p x = x + algebraMap k[X] E (X ^ 2) := fun x hx => by
    have := aeval_eq_zero_of_dvd_aeval_eq_zero d1 (show aeval x Q = 0 by rw [← eval_map_algebraMap]; exact isRoot_of_mem_roots hx)
    simp only [map_sub, map_add, aeval_X, aeval_C, map_pow (aeval x)] at this
    rw [frobenius_def]; linear_combination this
  have f := congrArg (frobenius E p) nc
  rw [map_neg, map_multiset_sum, Multiset.map_congr rfl rt, Multiset.sum_map_add, Multiset.map_id', Multiset.map_const', Multiset.sum_replicate, ← cd, frobenius_def] at f
  have := eq_zero_of_artinSchreier_rational_solution hp.1 p2 (P := Q.nextCoeff) (c := -Q.natDegree) one_ne_zero (ij (by
    simp only [one_pow, mul_one, map_sub, map_mul, map_pow (algebraMap k[X] E) Q.nextCoeff, map_neg, map_natCast]
    rw [f, nc, nsmul_eq_mul]; ring))
  rw [neg_eq_zero, CharP.cast_eq_zero_iff k p] at this
  exact absurd (Nat.le_of_dvd l0 this) l.not_ge
end
theorem exists_valuationSubring_of_subring_prod {K S : Type} [Field K] [CommRing S] [IsDomain S] (Γ : Subring (K × S)) (fn : ∀ G, (0, G) ∈ Γ → G = 0) :
    ∃ U : ValuationSubring K, ∀ a G, (a, G) ∈ Γ → a ∈ U ∧ (U.valuation a < 1 ↔ G = 0) := by
  let f : Γ →+* K := (RingHom.fst _ _).comp Γ.subtype
  let P := RingHom.ker ((RingHom.snd K S).comp Γ.subtype)
  have : P.IsPrime := RingHom.ker_isPrime _
  have u : ∀ y : P.primeCompl, IsUnit (f y) := fun y => Ne.isUnit fun e => y.2 (fn y.1.1.2 (by
    have := y.1.2; rw [← show y.1.1.1 = 0 from e]; exact this))
  obtain ⟨U, h, lh⟩ := IsLocalRing.exists_factor_valuationRing (IsLocalization.lift (S := Localization.AtPrime P) u)
  refine ⟨U, fun a G m => ?_⟩
  have e : IsLocalization.lift (S := Localization.AtPrime P) u (algebraMap _ _ (⟨_, m⟩ : Γ)) = a := IsLocalization.lift_eq u _
  refine ⟨e ▸ h _, ?_⟩
  have := (isUnit_map_iff ((IsLocalization.lift (S := Localization.AtPrime P) u).codRestrict U.toSubring h) (algebraMap _ _ (⟨_, m⟩ : Γ))).trans (IsLocalization.AtPrime.isUnit_to_map_iff _ P _)
  replace this := (U.valuation_eq_one_iff ⟨_, h _⟩).symm.trans this
  simp only [e] at this
  have l : U.valuation a ≤ 1 := (U.valuation_le_one_iff _).2 (e ▸ h _)
  rw [lt_iff_le_and_ne, and_iff_right l, Ne, this]
  exact not_not
section
variable {p : ℕ} [hp : Fact p.Prime] {K k : Type} [Field K] [Algebra (Qb p) K] [Field k] {Γ : Subring (K × k⟦X⟧)} {U : ValuationSubring K} {B : Set K}
variable (p Γ B) in
def tlN : Prop := ∀ (ι : Type) [Fintype ι] (a : ι → K), (∀ i, a i ∈ B) → a ≠ 0 → ∃ c : Qb p, c ≠ 0 ∧ ∃ P : ι → k[X], P ≠ 0 ∧ ∀ i, (c • a i, (P i : k⟦X⟧)) ∈ Γ
omit hp in
theorem sum_mem_subring_prod_powerSeries {ι : Type} [Fintype ι] {a : ι → K} {G : ι → k⟦X⟧} (h : ∀ i, (a i, G i) ∈ Γ) : (∑ i, a i, ∑ i, G i) ∈ Γ := by
  rw [← Prod.mk.eta (p := (∑ i, a i, ∑ i, G i))]
  have := Γ.sum_mem (t := Finset.univ) fun i _ => h i
  convert this using 1
  ext1
  · simp [Prod.fst_sum]
  · simp [Prod.snd_sum]
theorem exists_polynomial_reductions_smul_mem (hU : ∀ a G, (a, G) ∈ Γ → a ∈ U ∧ (U.valuation a < 1 ↔ G = 0)) (N : tlN p Γ B) {ι : Type} [Fintype ι] {x a : ι → K} {ξ : ι → k⟦X⟧} (hx : ∀ i, (x i, ξ i) ∈ Γ)
    (ind : ∀ P : ι → k[X], ∑ i, P i * ξ i = 0 → P = 0) {e b : K} (hb : b ∈ B) (b0 : b ≠ 0) (ha : ∀ i, a i ∈ B) (h : b * e = ∑ i, a i * x i) (eU : e ∈ U) :
    ∃ (c : Qb p) (Q : k[X]) (P : ι → k[X]), Q ≠ 0 ∧ (c • b, (Q : k⟦X⟧)) ∈ Γ ∧ (∀ i, (c • a i, (P i : k⟦X⟧)) ∈ Γ) ∧ (c • b * e, ∑ i, P i * ξ i) ∈ Γ := by
  obtain ⟨c, -, P, P0, hP⟩ := N (Option ι) (fun o => o.elim b a) (by rintro (_ | i); exacts [hb, ha i]) fun e => b0 (congrFun e none)
  have m : (c • b * e, ∑ i, P (some i) * ξ i) ∈ Γ := by
    rw [smul_mul_assoc, h, Finset.smul_sum]
    exact sum_mem_subring_prod_powerSeries fun i => by rw [← smul_mul_assoc]; exact Γ.mul_mem (hP (some i)) (hx i)
  refine ⟨c, P none, fun i => P (some i), fun Q0 => P0 ?_, hP none, fun i => hP (some i), m⟩
  have := ind _ ((hU _ _ m).2.1 (AbsoluteGenusZero.N.valuation_mul_lt_one_of_mem₇ U ((hU _ _ (hP none)).2.2 (by simp [Q0])) eU))
  funext o
  cases o
  exacts [Q0, congrFun this _]
end
end ProPGrothendieck.CurveTowers.O
