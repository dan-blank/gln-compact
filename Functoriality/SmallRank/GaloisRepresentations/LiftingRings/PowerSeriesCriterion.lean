import Functoriality.SmallRank.GaloisRepresentations.LiftingRings.FlagStatement
import Functoriality.SmallRank.GaloisRepresentations.ImprimitiveImage.Arithmetic
import Functoriality.SmallRank.GaloisRepresentations.LiftingRings.FrobeniusReciprocity
section

namespace LiftingRingComputation

open MvPolynomial IsLocalRing

universe u

variable {E : Type u} [Field E] {n : ℕ}

theorem approx {A : Type u} [CommRing A] [Algebra E A] (r : Fin n → A) (J : Ideal A)
    (hJ : J = Ideal.span (Set.range r)) (h : ∀ a, ∃ c : E, a - algebraMap E A c ∈ J) (N : ℕ)
    (a : A) : ∃ p : MvPolynomial (Fin n) E, a - aeval r p ∈ J ^ N := by
  have hmap : J = (idealOfVars (Fin n) E).map (aeval r : MvPolynomial (Fin n) E →ₐ[E] A) := by
    rw [hJ, idealOfVars, Ideal.map_span, ← Set.range_comp]
    congr 2
    funext i
    simp
  have key : ∀ N, ∀ a ∈ J ^ N, ∃ p : MvPolynomial (Fin n) E, a - aeval r p ∈ J ^ (N + 1) := by
    intro N a ha
    have ha' := ha
    rw [hmap, ← Ideal.map_pow, Ideal.map] at ha'
    have hle : Ideal.span ((aeval r : MvPolynomial (Fin n) E →ₐ[E] A) ''
      ((idealOfVars (Fin n) E) ^ N : Ideal _)) = J ^ N := by rw [hmap, ← Ideal.map_pow, Ideal.map]
    clear ha
    induction ha' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, -, rfl⟩ := hx
      exact ⟨p, by simp⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, hp⟩ := hx
      obtain ⟨q, hq⟩ := hy
      exact ⟨p + q, by convert add_mem hp hq using 1; rw [map_add]; ring⟩
    | smul b x hx' hx =>
      obtain ⟨p, hp⟩ := hx
      obtain ⟨c, hc⟩ := h b
      have hx'' : x ∈ J ^ N := hle ▸ hx'
      refine ⟨C c * p, ?_⟩
      have h1 : x * (b - algebraMap E A c) ∈ J ^ (N + 1) := by
        rw [pow_succ]
        exact Ideal.mul_mem_mul hx'' hc
      convert add_mem h1 (Ideal.mul_mem_left _ (algebraMap E A c) hp) using 1
      rw [map_mul, aeval_C, smul_eq_mul]
      ring
  induction N with
  | zero => exact ⟨0, by simp⟩
  | succ N ih =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨q, hq⟩ := key N _ hp
    exact ⟨p + q, by convert hq using 1; rw [map_add]; ring⟩

theorem eq_span_of_le_span_sup_sq_via_nakayama {A : Type u} [CommRing A] (r : Fin n → A) (J : Ideal A) (hfg : J.FG)
    (hj : J ≤ (⊥ : Ideal A).jacobson) (hr : ∀ i, r i ∈ J)
    (h : J ≤ Ideal.span (Set.range r) ⊔ J ^ 2) : J = Ideal.span (Set.range r) := by
  refine le_antisymm (Submodule.le_of_le_smul_of_le_jacobson_bot hfg hj ?_)
    (Ideal.span_le.2 (Set.range_subset_iff.2 hr))
  rwa [smul_eq_mul, ← sq]

theorem X_mem (i : Fin n) : (X i : MvPolynomial (Fin n) E) ∈ idealOfVars (Fin n) E :=
  Ideal.subset_span ⟨i, rfl⟩

theorem taylor (p : MvPolynomial (Fin n) E) : ∃ (c₀ : E) (c : Fin n → E),
    p - C c₀ - ∑ i, c i • X i ∈ idealOfVars (Fin n) E ^ 2 := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨a, 0, by simp⟩
  | add p q hp hq =>
    obtain ⟨a, c, h⟩ := hp
    obtain ⟨a', c', h'⟩ := hq
    refine ⟨a + a', c + c', ?_⟩
    convert add_mem h h' using 1
    simp only [map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    ring
  | mul_X p j hp =>
    obtain ⟨a, c, h⟩ := hp
    refine ⟨0, Pi.single j a, ?_⟩
    have h1 : (∑ i, c i • X i) * X j ∈ idealOfVars (Fin n) E ^ 2 := by
      rw [sq]
      exact Ideal.mul_mem_mul (Ideal.sum_mem _ fun i _ => by
        rw [smul_eq_C_mul]; exact Ideal.mul_mem_left _ _ (X_mem i)) (X_mem j)
    convert add_mem (Ideal.mul_mem_right (X j) _ h) h1 using 1
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp), Pi.single_eq_same,
      smul_eq_C_mul, map_zero]
    ring

theorem taylor0 (p : MvPolynomial (Fin n) E) : ∃ c₀ : E, p - C c₀ ∈ idealOfVars (Fin n) E := by
  obtain ⟨a, c, h⟩ := taylor p
  refine ⟨a, ?_⟩
  have h1 : ∑ i, c i • X i ∈ idealOfVars (Fin n) E := Ideal.sum_mem _ fun i _ => by
    rw [smul_eq_C_mul]; exact Ideal.mul_mem_left _ _ (X_mem i)
  simpa using add_mem (Ideal.pow_le_self two_ne_zero h) h1

abbrev TruncatedPolynomialRing (E : Type u) [Field E] (n N : ℕ) : Type u :=
  MvPolynomial (Fin n) E ⧸ idealOfVars (Fin n) E ^ N

theorem nil_of_mem {N : ℕ} {p : MvPolynomial (Fin n) E} (h : p ∈ idealOfVars (Fin n) E) :
    IsNilpotent (Ideal.Quotient.mk _ p : TruncatedPolynomialRing E n N) :=
  ⟨N, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.pow_mem_pow h N⟩

theorem exists_isNilpotent_sub_algebraMap {N : ℕ} (a : TruncatedPolynomialRing E n N) : ∃ c : E, IsNilpotent (a - algebraMap E _ c) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨c, hc⟩ := taylor0 p
  exact ⟨c, nil_of_mem hc⟩

theorem artinian_PN_succ (N : ℕ) : IsArtinLocalAlgebra E (TruncatedPolynomialRing E n (N + 1)) := by
  have aug : TruncatedPolynomialRing E n (N + 1) →ₐ[E] E := Ideal.Quotient.liftₐ _ (aeval fun _ => 0) fun a ha => by
    have : idealOfVars (Fin n) E ≤ RingHom.ker (aeval (R := E) fun _ : Fin n => (0 : E)) :=
      Ideal.span_le.2 (Set.range_subset_iff.2 fun i => by simp)
    exact this (Ideal.pow_le_self (Nat.succ_ne_zero N) ha)
  have : Nontrivial (TruncatedPolynomialRing E n (N + 1)) := aug.toRingHom.domain_nontrivial
  refine ⟨?_, ?_, ⟨aug⟩⟩
  · have : Algebra.IsIntegral E (TruncatedPolynomialRing E n (N + 1)) := ⟨fun a => by
      obtain ⟨c, k, hk⟩ := exists_isNilpotent_sub_algebraMap a
      have h1 : IsIntegral E (a - algebraMap E _ c) := by
        rcases k with _ | k
        · exact absurd (pow_zero (a - algebraMap E _ c) ▸ hk) one_ne_zero
        · exact IsIntegral.of_pow (Nat.succ_pos k) (hk ▸ isIntegral_zero)
      simpa using h1.add (isIntegral_algebraMap (x := c))⟩
    exact Algebra.IsIntegral.finite
  · refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
    obtain ⟨c, hc⟩ := exists_isNilpotent_sub_algebraMap a
    by_cases h : c = 0
    · right
      rw [h, map_zero, sub_zero] at hc
      exact hc.isUnit_one_sub
    · left
      simpa using hc.isUnit_add_right_of_commute ((IsUnit.mk0 c h).map (algebraMap E _))
        (Commute.all _ _)

theorem exists_gens {R : Type u} [CommRing R] [IsLocalRing R] [Algebra E R] (x : R →ₐ[E] E)
    (hfg : (maximalIdeal R).FG) : ∃ (n : ℕ) (r : Fin n → R),
      maximalIdeal R = Ideal.span (Set.range r) ∧
      ∀ c : Fin n → E, ∑ i, c i • r i ∈ maximalIdeal R ^ 2 → c = 0 := by
  have hx : ∀ a, a - algebraMap E R (x a) ∈ maximalIdeal R := fun a h => by
    simpa using h.map x
  have hsm : ∀ (a : R) (v : (maximalIdeal R).Cotangent), a • v = x a • v := fun a v => by
    have := Ideal.Cotangent.smul_eq_zero_of_mem (hx a) v
    rwa [sub_smul, algebraMap_smul, sub_eq_zero] at this
  have h1 : Module.Finite R (maximalIdeal R) := Module.Finite.iff_fg.2 hfg
  have h2 : Module.Finite R (maximalIdeal R).Cotangent :=
    Module.Finite.of_surjective _ (maximalIdeal R).toCotangent_surjective
  have h3 : Module.Finite E (maximalIdeal R).Cotangent := by
    obtain ⟨s, hs⟩ := h2.fg_top
    refine ⟨s, eq_top_iff.2 fun v _ => ?_⟩
    have hv : v ∈ Submodule.span R (s : Set _) := hs ▸ Submodule.mem_top
    induction hv using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem (hx trivial) (hy trivial)
    | smul b x _ hx => exact hsm b x ▸ Submodule.smul_mem _ _ (hx trivial)
  let e := Module.finBasis E (maximalIdeal R).Cotangent
  choose r hr using fun i => (maximalIdeal R).toCotangent_surjective (e i)
  have hsum : ∀ c : _ → E, (maximalIdeal R).toCotangent (∑ i, c i • r i) = ∑ i, c i • e i :=
    fun c => by simp only [map_sum, LinearMap.map_smul_of_tower, hr]
  refine ⟨_, fun i => r i, eq_span_of_le_span_sup_sq_via_nakayama _ _ hfg (maximalIdeal_le_jacobson _) (fun i => (r i).2)
    fun a ha => ?_, fun c hc => ?_⟩
  · let c := e.repr ((maximalIdeal R).toCotangent ⟨a, ha⟩)
    have := (Ideal.toCotangent_eq _).1 ((hsum c).trans (e.sum_repr _)).symm
    refine Submodule.mem_sup.2 ⟨∑ i, c i • (r i : R), Ideal.sum_mem _ fun i _ => ?_, _, this, ?_⟩
    · rw [Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    · simp
  · have : ∑ i, c i • e i = 0 := by
      rw [← hsum, Ideal.toCotangent_eq_zero]
      simpa using hc
    exact funext (Fintype.linearIndependent_iff.1 e.linearIndependent c this)

end LiftingRingComputation
end
section

namespace LiftingRingComputation

open Matrix

universe u

variable {E : Type u} [Field E] [TopologicalSpace E] [IsTopologicalRing E]

def W (E : Type u) [Field E] [TopologicalSpace E] {X V : Type u} [TopologicalSpace X]
    [AddCommGroup V] [Module E V] (f : X → V) : Prop := ∀ l : V →ₗ[E] E, Continuous fun x => l (f x)

section
variable {X Y V V' : Type u} [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup V] [Module E V]
  [AddCommGroup V'] [Module E V']

omit [IsTopologicalRing E] in
theorem W.const (v : V) : W E (fun _ : X => v) := fun _ => continuous_const

theorem W.add {f g : X → V} (hf : W E f) (hg : W E g) : W E (fun x => f x + g x) := fun l => by
  simp only [map_add]
  exact (hf l).add (hg l)

theorem W.sub {f g : X → V} (hf : W E f) (hg : W E g) : W E (fun x => f x - g x) := fun l => by
  simp only [map_sub]
  exact (hf l).sub (hg l)

theorem W.sum {ι : Type*} (s : Finset ι) {f : ι → X → V} (hf : ∀ i, W E (f i)) :
    W E (fun x => ∑ i ∈ s, f i x) := fun l => by
  simpa using continuous_finsetSum s fun i _ => hf i l

theorem W.smul {a : X → E} {f : X → V} (ha : Continuous a) (hf : W E f) :
    W E (fun x => a x • f x) := fun l => by
  simp only [map_smul, smul_eq_mul]
  exact ha.mul (hf l)

omit [IsTopologicalRing E] in
theorem W.comp {f : X → V} (hf : W E f) {g : Y → X} (hg : Continuous g) :
    W E (fun y => f (g y)) := fun l => (hf l).comp hg

omit [IsTopologicalRing E] in
theorem W.lin {f : X → V} (hf : W E f) (φ : V →ₗ[E] V') : W E (fun x => φ (f x)) :=
  fun l => hf (l.comp φ)

theorem W.mul {B : Type u} [CommRing B] [Algebra E B] [Module.Finite E B] {f g : X → B}
    (hf : W E f) (hg : W E g) : W E (fun x => f x * g x) := by
  let e := Module.finBasis E B
  have : (fun x => f x * g x) =
      fun x => ∑ a, e.coord a (f x) • (LinearMap.mulLeft E (e a)) (g x) := by
    funext x
    calc f x * g x = (∑ a, e.repr (f x) a • e a) * g x := by rw [e.sum_repr]
      _ = _ := by rw [Finset.sum_mul]; simp
  rw [this]
  exact W.sum _ fun a => W.smul (hf _) (hg.lin _)
end

variable {G : Type u} [Group G] [TopologicalSpace G]

theorem Tate.h2 {ε : G →* Eˣ} (h : Tate ε) (d : ℕ) (hd : 2 ≤ d) : HTwoVanishes (ε ^ d) := by
  refine h.2.2 d fun a ha => by_contra fun h0 => h.2.1 ?_
  have : ε ^ (1 - (d : ℤ)) = 1 := by
    ext s
    simpa using mul_right_cancel₀ h0 ((ha s).trans (one_mul a).symm)
  exact (isOfFinOrder_iff_zpow_eq_one (x := ε)).2 ⟨1 - (d : ℤ), by omega, by exact this⟩

section Up
variable {A : Type u} [CommRing A] {m : ℕ}

theorem Upper.mul {M N : Matrix (Fin m) (Fin m) A} (hM : Upper M) (hN : Upper N) :
    Upper (M * N) := fun i j hij => by
  rw [mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h : k < i
  · rw [hM i k h, zero_mul]
  · rw [hN k j (by omega), mul_zero]

theorem Upper.inv {g : GL (Fin m) A} (h : Upper g.val) : Upper (g⁻¹).val := by
  have : Invertible g.val := g.invertible
  have h1 : g.val.BlockTriangular id := fun i j hij => h i j hij
  have h2 := Matrix.blockTriangular_inv_of_blockTriangular h1
  intro i j hij
  have := h2 (i := i) (j := j) hij
  rwa [← Matrix.coe_units_inv] at this

end Up

end LiftingRingComputation
end
section

namespace LiftingRingComputation

open Matrix IsLocalRing

universe u

variable {m : ℕ}

theorem exists_row_operation {O E : Type u} [CommRing O] [CommRing E] (φ : O →+* E) (c : Fin m) (a : Fin m → O)
    (ha : a c = 0) : ∃ k : GL (Fin m) O, ∀ (h : GL (Fin m) E) i j,
      (GeneralLinearGroup.map φ k * h).val i j = h.val i j + φ (a i) * h.val c j := by
  let N : Matrix (Fin m) (Fin m) O := Matrix.of fun i j => if j = c then a i else 0
  have hN : N * N = 0 := by
    ext i j
    simp [N, mul_apply, ha]
  refine ⟨⟨1 + N, 1 - N, by simp [add_mul, mul_sub, hN], by simp [mul_add, sub_mul, hN]⟩,
    fun h i j => ?_⟩
  change ((1 + N).map φ * h.val) i j = _
  rw [Matrix.map_add _ (map_add φ), Matrix.map_one _ (map_zero φ) (map_one φ), Matrix.add_mul,
    Matrix.one_mul, Matrix.add_apply]
  simp [N, mul_apply, apply_ite φ]

theorem iwasawa {O E : Type u} [CommRing O] [IsDomain O] [ValuationRing O] [Field E]
    [Algebra O E] [IsFractionRing O E] (g : GL (Fin m) E) :
    ∃ g₀ : GL (Fin m) O, SameFlag (GeneralLinearGroup.map (algebraMap O E) g₀) g := by
  have key : ∀ c : ℕ, ∃ k : GL (Fin m) O, ∀ i j : Fin m, j.val < c → j < i →
      (GeneralLinearGroup.map (algebraMap O E) k * g).val i j = 0 := by
    intro c
    induction c with
    | zero => exact ⟨1, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ c ih =>
      obtain ⟨k, hk⟩ := ih
      by_cases hc : c < m
      swap
      · exact ⟨k, fun i j _ h => hk i j (by omega) h⟩
      set h := GeneralLinearGroup.map (algebraMap O E) k * g with hh
      let c' : Fin m := ⟨c, hc⟩
      obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image (Finset.Ici c')
        (fun i => ValuationRing.valuation O E (h.val i c')) ⟨c', by simp⟩
      simp only [Finset.mem_Ici] at hr hmax
      have hdiv : ∀ i, ∃ a : O, c' ≤ i → h.val i c' = algebraMap O E a * h.val r c' := by
        intro i
        by_cases hi : c' ≤ i
        swap
        · exact ⟨0, fun h => absurd h hi⟩
        by_cases h0 : h.val r c' = 0
        · have := hmax i hi
          rw [h0, map_zero, le_zero_iff, map_eq_zero] at this
          exact ⟨0, fun _ => by simp [this]⟩
        · obtain ⟨a, ha⟩ := (ValuationRing.mem_integer_iff O E (h.val i c' / h.val r c')).1 (by
            rw [Valuation.mem_integer_iff, map_div₀]
            exact div_le_one_of_le₀ (hmax i hi) zero_le)
          exact ⟨a, fun _ => by rw [ha, div_mul_cancel₀ _ h0]⟩
      choose a ha using hdiv
      obtain ⟨k₁, hk₁⟩ := exists_row_operation (algebraMap O E) r
        (fun i => if i = c' ∧ i ≠ r then 1 - a c' else 0) (by simp)
      obtain ⟨k₂, hk₂⟩ := exists_row_operation (algebraMap O E) c'
        (fun i => if c' < i then - a i else 0) (by simp)
      refine ⟨k₂ * k₁ * k, fun i j hj hij => ?_⟩
      rw [map_mul, map_mul, mul_assoc, mul_assoc, ← hh, hk₂, hk₁, hk₁]
      have hr' : c ≤ r.val := hr
      by_cases hjc : j = c'
      · subst hjc
        have h1 := ha i hij.le
        have h2 := ha c' le_rfl
        by_cases hcr : c' = r
        · simp [hij, hij.ne', h1, hcr.symm]
        · simp only [hij, hij.ne', hcr, false_and, if_false, if_true, map_zero, ne_eq,
            not_false_eq_true, and_self, map_neg, map_sub, map_one]
          rw [h1]
          linear_combination (-algebraMap O E (a i)) * h2
      · have hj' : j.val < c := by
          have : j.val ≠ c := fun e => hjc (Fin.ext e)
          omega
        rw [hk i j hj' hij, hk r j hj' (by rw [Fin.lt_def]; omega), hk c' j hj' hj']
        simp
  obtain ⟨k, hk⟩ := key m
  exact ⟨k⁻¹, fun i j hij => by simpa using hk i j j.2 hij⟩

end LiftingRingComputation
end
section

namespace LiftingRingComputation

open Matrix

universe u

variable {G E : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Field E]
  [TopologicalSpace E] [IsTopologicalRing E] {m : ℕ} {B A : Type u} [CommRing B] [Algebra E B]
  [CommRing A] [Algebra E A]

omit [Group G] [IsTopologicalGroup G] in
theorem W.conj [Module.Finite E B] {T : G → Matrix (Fin m) (Fin m) B}
    (h : ∀ i j, W E fun s => T s i j) (P Q : Matrix (Fin m) (Fin m) B) (i j) :
    W E fun s => (P * T s * Q) i j := by
  simp only [mul_apply]
  exact W.sum _ fun k => (W.sum _ fun l => (W.const _).mul (h l k)).mul (W.const _)

end LiftingRingComputation
end
section

namespace LiftingRingComputation

open Matrix IsLocalRing

universe u

variable {m : ℕ} {G : Type u} [Group G]

theorem IsPt.push {O A B : Type u} [CommRing O] [CommRing A] [CommRing B] [Algebra O A]
    [Algebra O B] {ε : G →* Oˣ} {g : GL (Fin m) A} {ρ : G →* GL (Fin m) A} (h : IsPt ε g ρ)
    (φ : A →ₐ[O] B) :
    IsPt ε (GeneralLinearGroup.map (φ : A →+* B) g) (push (φ : A →+* B) ρ) := fun s => by
  have e : (GeneralLinearGroup.map (φ : A →+* B) g)⁻¹ * LiftingRingComputation.push (φ : A →+* B) ρ s *
      GeneralLinearGroup.map (φ : A →+* B) g =
      GeneralLinearGroup.map (φ : A →+* B) (g⁻¹ * ρ s * g) := by simp [LiftingRingComputation.push]
  rw [e]
  exact ⟨fun i j hij => (congrArg φ ((h s).1 i j hij)).trans (map_zero φ),
    fun i => (congrArg φ ((h s).2 i)).trans (φ.commutes _)⟩

variable [TopologicalSpace G] [IsTopologicalGroup G]

end LiftingRingComputation
end
section

namespace LiftingRingComputation

open MvPolynomial IsLocalRing

universe u

variable {E : Type u} [Field E] {n : ℕ}

def Lifts (E R : Type u) [Field E] [CommRing R] [Algebra E R] : Prop :=
  ∀ (B A : Type u) [CommRing B] [Algebra E B] [CommRing A] [Algebra E A], IsArtinLocalAlgebra E B → IsArtinLocalAlgebra E A →
    ∀ (φ : B →ₐ[E] A), Function.Surjective φ → ∀ f : R →ₐ[E] A, ∃ f' : R →ₐ[E] B, φ.comp f' = f

section
variable {R : Type u} [CommRing R] [IsLocalRing R] [Algebra E R] {r : Fin n → R}

theorem pow_le_comap (hr : maximalIdeal R = Ideal.span (Set.range r)) (N : ℕ) :
    idealOfVars (Fin n) E ^ N ≤
      (maximalIdeal R ^ N).comap (aeval r : MvPolynomial (Fin n) E →ₐ[E] R) := by
  refine le_trans (Ideal.pow_right_mono ?_ N) (Ideal.le_comap_pow _ N)
  refine Ideal.span_le.2 (Set.range_subset_iff.2 fun i => ?_)
  simpa [hr] using Ideal.subset_span (Set.mem_range_self i)

theorem psi_surj (x : R →ₐ[E] E) (hr : maximalIdeal R = Ideal.span (Set.range r)) (N : ℕ) :
    Function.Surjective (Ideal.quotientMapₐ _ _ (pow_le_comap (E := E) hr N)) := by
  intro a
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨p, hp⟩ := approx (E := E) r _ hr
    (fun a => ⟨x a, fun h => by simpa using h.map x⟩) N a
  exact ⟨Ideal.Quotient.mk _ p, (Ideal.Quotient.eq.2 hp).symm⟩

theorem comap_two (hr : maximalIdeal R = Ideal.span (Set.range r))
    (hi : ∀ c : Fin n → E, ∑ i, c i • r i ∈ maximalIdeal R ^ 2 → c = 0)
    (p : MvPolynomial (Fin n) E) (hp : aeval r p ∈ maximalIdeal R ^ 2) :
    p ∈ idealOfVars (Fin n) E ^ 2 := by
  obtain ⟨a, c, h⟩ := taylor p
  have h1 : algebraMap E R a + ∑ i, c i • r i ∈ maximalIdeal R ^ 2 := by
    have := sub_mem hp (Ideal.mem_comap.1 (pow_le_comap hr 2 h))
    simpa [sub_sub] using this
  have h2 : ∑ i, c i • r i ∈ maximalIdeal R := Ideal.sum_mem _ fun i _ => by
    rw [Algebra.smul_def, hr]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  have h3 : a = 0 := by_contra fun h0 =>
    (by simpa using sub_mem (Ideal.pow_le_self two_ne_zero h1) h2 :
      algebraMap E R a ∈ maximalIdeal R) ((IsUnit.mk0 a h0).map _)
  rw [h3, map_zero, zero_add] at h1
  simpa [h3, hi c h1] using h

theorem comap_pow (x : R →ₐ[E] E) (hL : Lifts E R) (hr : maximalIdeal R = Ideal.span (Set.range r))
    (hi : ∀ c : Fin n → E, ∑ i, c i • r i ∈ maximalIdeal R ^ 2 → c = 0) (N : ℕ)
    (p : MvPolynomial (Fin n) E) (hp : aeval r p ∈ maximalIdeal R ^ (N + 2)) :
    p ∈ idealOfVars (Fin n) E ^ (N + 2) := by
  let e₂ := AlgEquiv.ofBijective (Ideal.quotientMapₐ _ _ (pow_le_comap (E := E) hr 2))
    ⟨Ideal.quotientMap_injective' (H := pow_le_comap (E := E) hr 2) (comap_two hr hi), psi_surj x hr 2⟩
  have hle : idealOfVars (Fin n) E ^ (N + 2) ≤ idealOfVars (Fin n) E ^ 2 :=
    Ideal.pow_le_pow_right (by omega)
  obtain ⟨f, hf⟩ := hL (TruncatedPolynomialRing E n (N + 2)) (TruncatedPolynomialRing E n 2) (artinian_PN_succ (N + 1)) (artinian_PN_succ 1)
    (Ideal.Quotient.factorₐ E hle) (Ideal.Quotient.factor_surjective hle)
    (e₂.symm.toAlgHom.comp (Ideal.Quotient.mkₐ E _))
  let J : Ideal (TruncatedPolynomialRing E n (N + 2)) := (idealOfVars (Fin n) E).map (Ideal.Quotient.mk _)
  have hJ : ∀ i, Ideal.Quotient.mk _ (X i) ∈ J := fun i => Ideal.mem_map_of_mem _ (X_mem i)
  have h1 : ∀ i, f (r i) - Ideal.Quotient.mk _ (X i) ∈ J ^ 2 := fun i => by
    obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (f (r i))
    have h2 := AlgHom.congr_fun hf (r i)
    have h3 : e₂ (Ideal.Quotient.mk _ (X i)) = Ideal.Quotient.mk _ (r i) :=
      congrArg (Ideal.Quotient.mk _) (aeval_X r i)
    rw [AlgHom.comp_apply, AlgHom.comp_apply, ← hq, Ideal.Quotient.mkₐ_eq_mk, ← h3] at h2
    have h4 : (Ideal.Quotient.mk _ q : TruncatedPolynomialRing E n 2) = Ideal.Quotient.mk _ (X i) := by simpa using h2
    rw [← hq, ← map_sub, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ (Ideal.Quotient.eq.1 h4)
  have h2 : ∀ i, f (r i) ∈ J := fun i => by
    simpa using add_mem (Ideal.pow_le_self two_ne_zero (h1 i)) (hJ i)
  have hJ0 : J ^ (N + 2) = ⊥ := by rw [← Ideal.map_pow, Ideal.map_quotient_self]
  have hspan : J = Ideal.span (Set.range fun i => f (r i)) := by
    refine eq_span_of_le_span_sup_sq_via_nakayama _ _ ((idealOfVars_fg _ _).map _) ?_ h2 ?_
    · refine le_trans ?_ (Ideal.radical_le_jacobson (I := ⊥))
      exact fun a ha => ⟨N + 2, hJ0 ▸ Ideal.pow_mem_pow ha _⟩
    · rw [Ideal.map_le_iff_le_comap]
      refine Ideal.span_le.2 (Set.range_subset_iff.2 fun i => ?_)
      exact Submodule.mem_sup.2 ⟨_, Ideal.subset_span ⟨i, rfl⟩, _, neg_mem (h1 i), by simp⟩
  have hg : ∀ q, f (aeval r q) = aeval (fun i => f (r i)) q := fun q =>
    AlgHom.congr_fun (comp_aeval r f) q
  have hk : ∀ a ∈ maximalIdeal R ^ (N + 2), f a = 0 := fun a ha => by
    have : maximalIdeal R ≤ J.comap f := by
      rw [hr]
      exact Ideal.span_le.2 (Set.range_subset_iff.2 h2)
    have := Ideal.le_comap_pow _ _ (Ideal.pow_right_mono this _ ha)
    rwa [hJ0, Ideal.mem_comap, Ideal.mem_bot] at this
  let θ : TruncatedPolynomialRing E n (N + 2) →ₐ[E] TruncatedPolynomialRing E n (N + 2) := Ideal.Quotient.liftₐ _ (f.comp (aeval r))
    fun q hq => hk _ (pow_le_comap hr _ hq)
  have hs : Function.Surjective θ := fun a => by
    obtain ⟨q, hq⟩ := approx (E := E) _ J hspan (fun a => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨c, hc⟩ := taylor0 a
      exact ⟨c, Ideal.mem_map_of_mem (Ideal.Quotient.mk _) hc⟩) (N + 2) a
    rw [hJ0, Ideal.mem_bot, sub_eq_zero, ← hg] at hq
    exact ⟨Ideal.Quotient.mk _ q, hq.symm⟩
  have := (artinian_PN_succ (E := E) (n := n) (N + 1)).1
  have hinj : Function.Injective θ :=
    (LinearMap.injective_iff_surjective (f := θ.toLinearMap)).2 hs
  exact Ideal.Quotient.eq_zero_iff_mem.1 (hinj ((hk _ hp).trans (map_zero θ).symm))

theorem comap_pow' (x : R →ₐ[E] E) (hL : Lifts E R) (hr : maximalIdeal R = Ideal.span (Set.range r))
    (hi : ∀ c : Fin n → E, ∑ i, c i • r i ∈ maximalIdeal R ^ 2 → c = 0) (N : ℕ)
    (p : MvPolynomial (Fin n) E) (hp : aeval r p ∈ maximalIdeal R ^ N) :
    p ∈ idealOfVars (Fin n) E ^ N := by
  rcases N with _ | _ | N
  · simp
  · obtain ⟨a, h⟩ := taylor0 p
    rw [← pow_one (idealOfVars _ _)] at h
    have h3 : a = 0 := by_contra fun h0 =>
      (by simpa using sub_mem hp (Ideal.mem_comap.1 (pow_le_comap hr 1 h)) :
        algebraMap E R a ∈ maximalIdeal R) ((IsUnit.mk0 a h0).map _)
    simpa [h3] using h
  · exact comap_pow x hL hr hi N p hp

end

theorem SameFlag.symm {A : Type u} [CommRing A] {m : ℕ} {g g' : GL (Fin m) A}
    (h : SameFlag g g') : SameFlag g' g := by
  simpa [SameFlag] using Upper.inv h

theorem SameFlag.trans {A : Type u} [CommRing A] {m : ℕ} {g g' g'' : GL (Fin m) A}
    (h : SameFlag g g') (h' : SameFlag g' g'') : SameFlag g g'' := by
  have := Upper.mul h h'
  rw [← Units.val_mul] at this
  simpa [SameFlag, mul_assoc] using this

theorem SameFlag.map {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) {m : ℕ}
    {g g' : GL (Fin m) A} (h : SameFlag g g') :
    SameFlag (Matrix.GeneralLinearGroup.map φ g) (Matrix.GeneralLinearGroup.map φ g') := by
  intro i j hij
  rw [← map_inv, ← map_mul]
  exact (congrArg φ (h i j hij)).trans (map_zero φ)

end LiftingRingComputation
end
