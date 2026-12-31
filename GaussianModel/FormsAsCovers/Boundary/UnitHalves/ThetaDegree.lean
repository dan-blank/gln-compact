import GaussianModel.FormsAsCovers.Boundary.UnitHalves.MeasureExtension

noncomputable section
namespace FormsAsCovers.Boundary.Half
open Grand Grand.Limit Grand.𝔸 Support Filter Topology Finset
variable {n D : ℕ} {P ι : Type} [Divisors P] {E : Type*} [Values E] {S : Support P n} (I : Degree S E) {c : P → Chain n} {w r : ℝ} {l : Multiset (P → ℝ)}

structure ClassesOn (l : Multiset (P → ℝ)) where
  A : Type
  [ring : CommRing A]
  cl : (P → ℝ) → A
  num : A →+ E
  num_prod {m : Multiset (P → ℝ)} : (∀ u ∈ m, S.IsDiv u) → num (m.map cl).prod = I.deg (m + l)
  ext {x y : A} : (∀ m : Multiset (P → ℝ), (∀ u ∈ m, S.IsDiv u) → num (x * (m.map cl).prod) = num (y * (m.map cl).prod)) → x = y

attribute [instance] ClassesOn.ring

open MvPolynomial in
instance : Nonempty (ClassesOn I l) := by
  classical
  let Φ : MvPolynomial (P → ℝ) ℝ →ₗ[ℝ] E := (basisMonomials _ ℝ).constr ℝ fun d => if ∀ u ∈ d.toMultiset, S.IsDiv u then I.deg (d.toMultiset + l) else 0
  have mon (m : Multiset (P → ℝ)) : (m.map X).prod = basisMonomials _ ℝ m.toFinsupp := by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons u m ih => rw [Multiset.map_cons, Multiset.prod_cons, ih, ← Multiset.singleton_add, map_add]; simp [X]
  have val (m : Multiset (P → ℝ)) : Φ (m.map X).prod = if ∀ u ∈ m, S.IsDiv u then I.deg (m + l) else 0 := by
    rw [mon, Module.Basis.constr_basis, Multiset.toFinsupp_toMultiset]
  let J : Ideal (MvPolynomial (P → ℝ) ℝ) := ⟨⟨⟨{x | ∀ y, Φ (x * y) = 0}, fun a b y => by rw [add_mul, map_add, a, b, add_zero]⟩, by simp⟩,
    fun z x a y => by rw [smul_eq_mul, mul_comm z, mul_assoc, a]⟩
  have prod (m : Multiset (P → ℝ)) : (m.map fun u => Ideal.Quotient.mk J (X u)).prod = Ideal.Quotient.mk J (m.map X).prod := by
    rw [map_multiset_prod, Multiset.map_map]; rfl
  refine ⟨_ ⧸ J, fun u => Ideal.Quotient.mk J (X u), QuotientAddGroup.lift J.toAddSubgroup Φ.toAddMonoidHom fun x a => by simpa using a 1,
    fun {m} d => by rw [prod]; exact (val m).trans (ite_eq_left d), ?_⟩
  rintro ⟨x⟩ ⟨y⟩ e
  have : Φ ∘ₗ .mulLeft ℝ x = Φ ∘ₗ .mulLeft ℝ y := (basisMonomials _ ℝ).ext <| Multiset.toFinsupp.surjective.forall.2 fun m => by
    rw [← mon]
    by_cases d : ∀ u ∈ m, S.IsDiv u
    · have := e m d
      rwa [prod] at this
    have : Φ ∘ₗ .mulRight ℝ (m.map X).prod = 0 := (basisMonomials _ ℝ).ext <| Multiset.toFinsupp.surjective.forall.2 fun k => by
      rw [← mon, LinearMap.comp_apply, LinearMap.mulRight_apply, ← Multiset.prod_add, ← Multiset.map_add, val]
      exact ite_eq_right fun h => d fun u x => h u (by simp [x])
    exact congr($this x).trans congr($this y).symm
  exact Ideal.Quotient.eq.2 fun z => by rw [sub_mul, map_sub]; exact sub_eq_zero.2 congr($this z)

namespace ClassesOn
variable {I} (R : ClassesOn I l) {u v : P → ℝ} {m : Multiset (P → ℝ)}

theorem num_cons (a : S.IsDiv u) (d : ∀ u ∈ m, S.IsDiv u) : R.num (R.cl u * (m.map R.cl).prod) = I.deg (u ::ₘ (m + l)) := by
  simpa using R.num_prod (Multiset.forall_mem_cons.2 ⟨a, d⟩)

theorem cl_add (V : S.Proper l) (a : S.IsDiv u) (b : S.IsDiv v) : R.cl (u + v) = R.cl u + R.cl v := R.ext fun m d => by
  rw [add_mul, map_add, R.num_cons a d, R.num_cons b d, R.num_cons (a.add b) d, I.add (proper_cons (proper_weaken V d) a) (proper_cons (proper_weaken V d) b)]

theorem cl_sub (V : S.Proper l) (a : S.IsDiv u) (b : S.IsDiv v) : R.cl (u - v) = R.cl u - R.cl v := by
  rw [eq_sub_iff_add_eq, ← R.cl_add V (a.sub b) b, sub_add_cancel]

theorem apart (V : S.Proper l) (a : S.IsDiv u) (b : S.IsDiv v) (z : ∀ p, u p = 0 ∨ v p = 0) : R.cl u * R.cl v = 0 := R.ext fun m d => by
  simpa [mul_assoc, I.null (proper_cons (proper_cons (proper_weaken V d) b) a).div (null_of_apart z)] using R.num_cons a (Multiset.forall_mem_cons.2 ⟨b, d⟩)

end ClassesOn

variable [HasField n] (h : Leg S c w)
include h

theorem exists_isProduct_theta [NeZero D] {x : ι → Euc (Fin n)} {χ : ι → Test (Fin n) ℝ} {s : Finset ι} (pl : ∀ i, IsPlateau r D (x i) (χ i)) (ne : s.Nonempty) :
    ∃ e Q, e = s.inf' ne (fun i => halves c w (χ i)) ∧ IsProduct I c w r D x χ s e Q ∧ ∀ {l} (R : ClassesOn I l) {X}, S.Proper l →
    (∀ i, R.cl (halves c w (χ i)) = X) → (X - R.cl e) ^ #s = 0 ∧ (Q.map R.cl).prod = ∑ a ∈ range #s, X ^ a * (X - R.cl e) ^ (#s - 1 - a) := by
  induction ne using Finset.Nonempty.cons_induction with
  | singleton i => exact ⟨_, _, rfl, isProduct_singleton I h pl i, fun R X _ e => by simp [e]⟩
  | cons i s m ne ih =>
    obtain ⟨e, Q, eq, H, ih⟩ := ih
    refine ⟨_, _, by rw [inf'_cons ne, eq, inf_comm], H.cons h m, fun R X V flat => ?_⟩
    obtain ⟨nil, ih⟩ := ih R V flat
    have d := h.isDiv (χ i)
    have a := R.apart V (H.div.sub (H.div.inf d)) (d.sub (H.div.inf d)) fun p => by rcases le_total (e p) (half (c p) w (χ i)) with h | h <;> simp [h]
    have b := congrArg R.cl (inf_add_sup e (halves c w (χ i)))
    rw [R.cl_sub V H.div (H.div.inf d), R.cl_sub V d (H.div.inf d), flat] at a
    rw [R.cl_add V (H.div.inf d) (H.div.sup d), R.cl_add V H.div d, flat] at b
    rw [card_cons, Nat.add_sub_cancel, geom_sum₂_succ_eq, Multiset.map_cons, Multiset.prod_cons, ih, eq_sub_of_add_eq' b]
    generalize R.cl (e ⊓ halves c w (χ i)) = y at a
    have pow (k : ℕ) : (X - y) * (X - y) ^ k = (X - y) * (X - R.cl e) ^ k := by
      induction k with
      | zero => simp
      | succ k ih => linear_combination (X - y) * ih + (X - R.cl e) ^ k * a
    refine ⟨by rw [pow_succ', pow, nil, mul_zero], ?_⟩
    rw [mul_sum _ _ (X - y)]
    simp only [mul_left_comm (X - y), pow]
    simp only [← mul_left_comm (X - y), ← mul_sum]
    linear_combination geom_sum₂_mul X (X - R.cl e) #s - nil

end FormsAsCovers.Boundary.Half
