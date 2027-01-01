import Mathlib
import Functoriality.SmallRank.PadicGroups.HyperspecialSubgroups.UnitsAreNorms

namespace UnitaryTraceComparison.Loc

theorem idem_pow (T : Type) [Monoid T] [Finite T] : ∃ N, 0 < N ∧ ∀ s : T, IsIdempotentElem (s ^ N) := by
  have h : ∀ s : T, ∃ N, 0 < N ∧ IsIdempotentElem (s ^ N) := fun s => by
    let _ : TopologicalSpace T := ⊥
    have : DiscreteTopology T := ⟨rfl⟩
    obtain ⟨_, ⟨N, hN, rfl⟩, h⟩ := exists_idempotent_in_compact_subsemigroup
      (fun _ => continuous_of_discreteTopology) {x | ∃ N, 0 < N ∧ s ^ N = x} ⟨_, 1, one_pos, rfl⟩
      (Set.toFinite _).isCompact (by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact ⟨a + b, by omega, pow_add _ _ _⟩)
    exact ⟨N, hN, h⟩
  choose f h1 h2 using h
  have := Fintype.ofFinite T
  refine ⟨∏ s, f s, Finset.prod_pos fun s _ => h1 s, fun s => ?_⟩
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem f (Finset.mem_univ s)
  rw [hm, pow_mul]; exact (h2 s).pow m

def cand {R : Type} [Ring R] (b b' : R) (N : ℕ) (g g' : R) : R :=
  1 + g + (1 - ((1 + g) * (1 + g')) ^ N) * (b * g + b')

theorem map_hilbert90_element {R R' F : Type} [Ring R] [Ring R'] [FunLike F R R'] [RingHomClass F R R'] (f : F)
    (b b' : R) (N : ℕ) (g g' : R) : f (cand b b' N g g') = cand (f b) (f b') N (f g) (f g') := by
  simp [cand]

theorem isUnit_hilbert90_element_of_idempotent {R : Type} [CommRing R] {b b' c g g' : R} {N : ℕ} (hN : 0 < N) (hg : g * g' = 1)
    (hc : c * (b' - b) = 1) (he : IsIdempotentElem (((1 + g) * (1 + g')) ^ N)) :
    IsUnit (cand b b' N g g') := by
  by_contra h
  obtain ⟨m, hm, h1⟩ := exists_max_ideal_of_mem_nonunits h
  let φ := Ideal.Quotient.mk m
  have : IsDomain (R ⧸ m) := Ideal.Quotient.isDomain m
  have h2 : φ (cand b b' N g g') = 0 := Ideal.Quotient.eq_zero_iff_mem.2 h1
  have h3 := congrArg φ hg
  have h4 := congrArg φ hc
  have h5 := he.map φ
  simp only [map_hilbert90_element, map_mul, map_sub, map_one, map_pow, map_add] at h2 h3 h4 h5
  unfold cand at h2
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 h5 with h6 | h6
  · rw [h6] at h2
    have h7 : 1 + φ g = 0 := by
      rcases mul_eq_zero.1 (eq_zero_of_pow_eq_zero h6) with h | h
      · exact h
      · linear_combination φ g * h - h3
    exact one_ne_zero (α := R ⧸ m) (by linear_combination φ c * h2 - h4 - φ c * (1 + φ b) * h7)
  · rw [h6, sub_self, zero_mul, add_zero] at h2
    rw [h2, zero_mul, zero_pow hN.ne'] at h6
    exact zero_ne_one h6

theorem isUnit_hilbert90_element_of_commute {R : Type} [Ring R] {b b' c g g' : R} {N : ℕ} (hN : 0 < N) (hg : g * g' = 1)
    (hc : c * (b' - b) = 1) (he : IsIdempotentElem (((1 + g) * (1 + g')) ^ N))
    (hs : ∀ x ∈ ({b, b', c, g, g'} : Set R), ∀ y ∈ ({b, b', c, g, g'} : Set R), x * y = y * x) :
    IsUnit (cand b b' N g g') := by
  let _ := Subring.closureCommRingOfComm (s := {b, b', c, g, g'}) (fun x hx y hy _ => hs x hx y hy)
  let S := Subring.closure ({b, b', c, g, g'} : Set R)
  have := isUnit_hilbert90_element_of_idempotent (R := S) (b := ⟨b, Subring.subset_closure (by simp)⟩)
    (b' := ⟨b', Subring.subset_closure (by simp)⟩) (c := ⟨c, Subring.subset_closure (by simp)⟩)
    (g := ⟨g, Subring.subset_closure (by simp)⟩) (g' := ⟨g', Subring.subset_closure (by simp)⟩) hN
    (Subtype.ext hg) (Subtype.ext hc) (Subtype.ext he)
  simpa [map_hilbert90_element] using this.map S.subtype

end UnitaryTraceComparison.Loc

namespace UnitaryTraceComparison.Loc
variable {k A : Type} [Field k] [Ring A] [Algebra k A] [StarRing k] [StarRing A] [StarModule k A]

def LocalHermitianConditions (k : Type) {A : Type} [Field k] [Ring A] [Algebra k A] (st : A → A) (J : Subgroup Aˣ) (γ d : Aˣ) : Prop :=
  d.val ∈ Algebra.adjoin k {γ.val} ∧ (∀ h : A, st γ * h * γ = h → st d * h * γ = h * d) ∧
    ∀ x, x⁻¹ * γ * x ∈ J → x⁻¹ * d * x ∈ J

omit [StarRing k] [StarModule k A] [StarRing A] in
theorem inv_mem_adj [FiniteDimensional k A] (γ : Aˣ) : (γ⁻¹).val ∈ Algebra.adjoin k {γ.val} := by
  let S := Algebra.adjoin k {γ.val}
  let g : S := ⟨γ, Algebra.self_mem_adjoin_singleton k _⟩
  have : Function.Injective (LinearMap.mulLeft k g) := fun x y h =>
    Subtype.ext ((Units.mul_right_inj γ).1 (congrArg Subtype.val h))
  obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective this 1
  have h : γ.val * y.val = 1 := congrArg Subtype.val hy
  rw [Units.inv_eq_of_mul_eq_one_right h]; exact y.2

theorem Q_lin (b : k) (g h : A) (H : star g * h * g = h) :
    star (algebraMap k A b * g + algebraMap k A (star b)) * h * g =
      h * (algebraMap k A b * g + algebraMap k A (star b)) := by
  simp only [← Algebra.smul_def, Algebra.algebraMap_eq_smul_one, star_add, star_smul, star_star, star_one,
    add_mul, mul_add, smul_mul_assoc, mul_smul_comm, H, one_mul, mul_one, add_comm]

theorem hilbert90_element_intertwines (b : k) (N : ℕ) (γ : Aˣ) (h : A) (H : star γ.val * h * γ = h) :
    star (cand (algebraMap k A b) (algebraMap k A (star b)) N γ (γ⁻¹).val) * h * γ =
      h * cand (algebraMap k A b) (algebraMap k A (star b)) N γ (γ⁻¹).val := by
  have h1 : star γ.val * h = h * (γ⁻¹).val := by rw [Units.eq_mul_inv_iff_mul_eq, H]
  have h2 : star (γ⁻¹).val * h = h * γ := by
    conv_lhs => rw [← H, ← mul_assoc, ← mul_assoc, ← star_mul, Units.mul_inv, star_one, one_mul]
  set s := (1 + γ.val) * (1 + (γ⁻¹).val) with hs
  have hs' : s = 2 + γ + (γ⁻¹).val := by
    rw [hs, mul_add, add_mul, add_mul, Units.mul_inv, ← one_add_one_eq_two]; noncomm_ring
  have h3 : SemiconjBy h s (star s) := by
    rw [SemiconjBy, hs', star_add, star_add, add_mul, add_mul, h1, h2, star_ofNat]; noncomm_ring
  have h4 : star (1 - s ^ N) * h = h * (1 - s ^ N) := by
    rw [star_sub, star_one, star_pow, sub_mul, ← (h3.pow_right N).eq]; noncomm_ring
  have h5 : Commute γ.val s := by
    rw [hs']; exact ((Commute.ofNat_right _ 2).add_right (.refl _)).add_right (Commute.refl γ).inv_right.units_val
  have h6 : Commute γ.val (1 - s ^ N) := (Commute.one_right _).sub_right (h5.pow_right N)
  have h7 := Q_lin b _ h H
  have h8 : Commute (algebraMap k A b * γ + algebraMap k A (star b)) (1 - s ^ N) :=
    (Commute.mul_left (Algebra.commute_algebraMap_left b _) h6).add_left (Algebra.commute_algebraMap_left _ _)
  unfold cand
  rw [← hs]
  generalize algebraMap k A b * γ + algebraMap k A (star b) = v at *
  generalize 1 - s ^ N = t at *
  rw [star_add, star_mul, add_mul, add_mul, mul_assoc (star v), h4, mul_assoc (star v), mul_assoc h t, ← h6.eq,
    ← mul_assoc, ← mul_assoc, h7, mul_assoc h v, h8.eq, star_add, add_mul, add_mul, H]
  simp only [star_one]; noncomm_ring

end UnitaryTraceComparison.Loc
section

open scoped WithZeroTopology Matrix
open WithZero DefiniteUnitaryGroup Matrix

namespace UnitaryTraceComparison.Loc
variable {k A ι : Type} [Field k] [Ring A] [Algebra k A] [Fintype ι] [DecidableEq ι] [Valued k ℤᵐ⁰]
  (ψ : A ≃ₐ[k] Matrix ι ι k) (O : Subring A) (hO : ∀ x, x ∈ O ↔ IsIntegralMatrix₆ Valued.v (ψ x))

include hO in
theorem ex_equiv : ∃ e : O ≃+* Matrix ι ι (Valued.v : Valuation k ℤᵐ⁰).valuationSubring,
    ∀ x, (e x).map Subtype.val = ψ x := by
  let f := ((Valued.v : Valuation k ℤᵐ⁰).valuationSubring.subtype.mapMatrix (m := ι))
  have hf : Function.Injective f := fun x y e => Matrix.ext fun i j => Subtype.ext (congr($e i j))
  let g : Matrix ι ι (Valued.v : Valuation k ℤᵐ⁰).valuationSubring →+* O :=
    (ψ.symm.toRingEquiv.toRingHom.comp f).codRestrict O fun x => (hO _).2 fun i j => by
      change Valued.v (ψ (ψ.symm (f x)) i j) ≤ 1
      rw [ψ.apply_symm_apply]; exact (x i j).2
  have hg : ∀ x, ψ (g x) = f x := fun x => ψ.apply_symm_apply _
  have : Function.Bijective g := ⟨fun x y e => hf (by rw [← hg, ← hg, e]), fun x =>
    ⟨of fun i j => ⟨ψ x i j, (hO _).1 x.2 i j⟩, Subtype.ext (ψ.injective ((hg _).trans rfl))⟩⟩
  refine ⟨(RingEquiv.ofBijective g this).symm, fun x => ?_⟩
  obtain ⟨y, rfl⟩ := this.2 x
  rw [hg]; congr 1; exact (RingEquiv.ofBijective g this).symm_apply_apply y

include hO in
theorem alg_mem {a : k} (ha : Valued.v a ≤ 1) : algebraMap k A a ∈ O := (hO _).2 fun i j => by
  rw [ψ.commutes, algebraMap_matrix_apply]; split_ifs <;> simp [ha]

variable [StarRing k] [StarRing A] (M : ℕ) (J : Subgroup Aˣ)
    (hJ : ∀ x, x ∈ J ↔ x.val ∈ O ∧ (x⁻¹).val ∈ O ∧ ∃ y ∈ O, x.val - 1 = M • y)

theorem pow_zero' {p : k} (hp : Valued.v p < 1) {x : k} (h : ∀ m : ℕ, Valued.v x ≤ Valued.v p ^ m) : x = 0 := by
  by_contra h0
  have h0 : Valued.v x ≠ 0 := by simpa using h0
  have h1 := (h (log (Valued.v x)).natAbs.succ).trans (pow_le_pow_left' (le_of_lt_one hp) _)
  rw [← WithZero.exp_nsmul, ← exp_log h0, exp_le_exp, log_exp] at h1
  simp only [nsmul_eq_mul, Nat.cast_succ, Int.natCast_natAbs] at h1
  have := neg_abs_le (log (Valued.v x))
  omega

end UnitaryTraceComparison.Loc
end
