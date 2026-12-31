import Motives.AbelianVarieties.Shtukas.FixedLattice.CharacteristicPolynomial

noncomputable section
namespace ShtukaTheory.Speed
open Polynomial Module

section Act
variable {A E : Type*} [Ring A] [Ring E]

structure IsAct (f : A → E) : Prop where
  one : f 1 = 1
  add (a b) : f (a + b) = f a + f b
  mul {a b} : Commute a b → f (a * b) = f a * f b

variable {f : A → E}

theorem IsAct.zsmul (h : IsAct f) (n : ℤ) (a) : f (n • a) = n • f a := map_zsmul (AddMonoidHom.mk' f h.add) n a
theorem IsAct.int (h : IsAct f) (n : ℤ) : f n = n := by simpa [h.one] using h.zsmul n 1
theorem IsAct.nat (h : IsAct f) (n : ℕ) : f n = n := by simpa using h.int n
theorem IsAct.zero (h : IsAct f) : f 0 = 0 := by simpa using h.int 0

theorem IsAct.pow (h : IsAct f) (a) (n : ℕ) : f (a ^ n) = f a ^ n := by
  induction n with
  | zero => simpa using h.one
  | succ n ih => rw [pow_succ, h.mul (.pow_self a n), ih, pow_succ]

theorem IsAct.aeval (h : IsAct f) (a) (p : ℤ[X]) : f (aeval a p) = aeval (f a) p := by
  induction p using Polynomial.induction_on' with
  | add p q x y => simp only [map_add, h.add, x, y]
  | monomial n c => simp only [aeval_monomial, ← Algebra.smul_def, h.zsmul, h.pow]

theorem IsAct.commute (h : IsAct f) {a b} (c : Commute a b) : Commute (f a) (f b) := by
  rw [commute_iff_eq, ← h.mul c, ← h.mul c.symm, c]

theorem isAct_hom (g : A →+* E) : IsAct g := ⟨g.map_one, g.map_add, fun _ => g.map_mul _ _⟩

theorem commute_aeval {a b : A} (c : Commute a b) (p : ℤ[X]) : Commute a (aeval b p) :=
  Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton ℤ b) c

def satur (B : Subring A) : Subring A where
  carrier := {a | ∃ m : ℤ, m ≠ 0 ∧ m • a ∈ B}
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  one_mem' := ⟨1, one_ne_zero, by simp⟩
  neg_mem' := fun ⟨m, h, k⟩ => ⟨m, h, by rw [smul_neg]; exact neg_mem k⟩
  add_mem' := fun ⟨m, h, k⟩ ⟨m', h', k'⟩ => ⟨m * m', mul_ne_zero h h', by
    rw [smul_add, mul_smul, mul_smul, smul_comm]; exact add_mem (zsmul_mem k _) (zsmul_mem k' _)⟩
  mul_mem' := fun ⟨m, h, k⟩ ⟨m', h', k'⟩ => ⟨m * m', mul_ne_zero h h', by
    rw [mul_smul_mul_comm]; exact mul_mem k k'⟩

theorem le_satur (B : Subring A) : B ≤ satur B := fun _ h => ⟨1, one_ne_zero, by simpa⟩

theorem aeval_mem {B : Subring A} {a : A} (h : a ∈ B) (p : ℤ[X]) : aeval a p ∈ B := by
  rw [aeval_eq_sum_range]; exact sum_mem fun _ _ => zsmul_mem (pow_mem h _) _

theorem mem_satur {B : Subring A} {F F' : A} {q : ℕ} (hq : q ≠ 0) (e : F * F' = q) (hF : F ∈ B) {p : ℤ[X]} (hp : p ≠ 0)
    (z : aeval F p = 0) : F' ∈ satur B := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ n ih =>
  have k : aeval F (p.divX * C (q : ℤ)) + p.coeff 0 • F' = 0 := by
    have := congrArg (aeval F · * F') p.divX_mul_X_add
    simpa [z, add_mul, mul_assoc, e] using this
  by_cases c : p.coeff 0 = 0
  · have d : p.divX ≠ 0 := fun d => hp (by rw [← p.divX_mul_X_add, d, c]; simp)
    have q0 : (q : ℤ) ≠ 0 := by simpa
    refine ih _ ?_ (mul_ne_zero d (C_ne_zero.2 q0)) (by simpa [c] using k) rfl
    have : p.natDegree ≠ 0 := fun h => hp (by rw [eq_C_of_natDegree_eq_zero h, c, C_0])
    rw [natDegree_mul_C q0, natDegree_divX_eq_natDegree_tsub_one]
    omega
  · exact ⟨_, c, eq_neg_of_add_eq_zero_right k ▸ neg_mem (aeval_mem hF _)⟩

theorem mul_divX {s : A} {h : ℤ[X]} (e : aeval s h = 0) : s * aeval s h.divX = -(h.coeff 0 : A) := by
  have := congrArg (aeval s) h.X_mul_divX_add
  exact eq_neg_of_add_eq_zero_left (by simpa [e] using this)

end Act

variable {R O : Type} [CommRing R] [Ring O] [Algebra R O]

theorem isAct_left : IsAct (LinearMap.mulLeft R : O → End R O) := isAct_hom (Algebra.lmul R O).toRingHom

theorem isAct_right : IsAct (LinearMap.mulRight R : O → End R O) :=
  ⟨by ext; simp, fun _ _ => by ext; simp [mul_add], fun c => by ext; simp [mul_assoc, c.eq]⟩

theorem biTrace_zsmul (c : ℤ) (b b' : O) : biTrace R (c • b) (c • b') = c ^ 2 * biTrace R b b' := by
  rw [biTrace, isAct_left.zsmul, isAct_right.zsmul, smul_mul_smul_comm, map_zsmul, zsmul_eq_mul, sq, Int.cast_mul]; rfl

theorem biTrace_map (e : O ≃ₐ[R] O) (b b' : O) : biTrace R (e b) (e b') = biTrace R b b' := by
  rw [biTrace, biTrace, ← LinearMap.trace_conj' (LinearMap.mulLeft R b * _) e.toLinearEquiv]
  congr 1
  ext z
  simp [LinearEquiv.conj_apply]

variable {C q t : ℕ} {F F' : O}

theorem Ordinary.map (h : Ordinary R C q F F' t) (e : O ≃ₐ[R] O) : Ordinary R C q (e F) (e F') t := by
  have a (x p) : aeval (R := ℤ) (e x) p = e (aeval x p) := ((isAct_hom e.toRingHom).aeval x p).symm
  refine ⟨h.prime, by rw [← map_mul, h.mul, map_natCast], by rw [← map_mul, h.mul', map_natCast], ?_, ?_, h.type_le, ?_⟩
  · simpa [a] using h.semisimple
  · simpa only [← map_pow, biTrace_map] using h.rational
  · simpa only [← map_add, a, ← map_mul, biTrace_map, EmbeddingLike.map_eq_zero_iff] using h.poly

theorem closure_four {E : Type*} [Ring E] {x : Fin 4 → E} (c : ∀ j k, Commute (x j) (x k)) (f : E →+ R)
    (h : ∀ a b c d : ℕ, IsRat (f (x 0 ^ a * x 1 ^ b * (x 2 ^ c * x 3 ^ d)))) {z : E}
    (hz : z ∈ satur (Subring.closure (.range x))) : IsRat (f z) := by
  obtain ⟨m, hm, hz⟩ := hz
  refine .of_mul hm ?_
  rw [← zsmul_eq_mul, ← map_zsmul]
  refine AddSubgroup.closure_induction (p := fun z _ => IsRat (f z)) (fun z hz => ?_) (by simpa using IsRat.int (R := R) 0)
    (fun _ _ _ _ a b => by simpa using a.add b) (fun _ _ a => by simpa using (IsRat.int (-1)).mul a)
    (Subring.mem_closure_iff.1 hz)
  have := Submonoid.isMulCommutative_closure (M := E) (s := .range x) (by rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩; intros; exact c j k)
  let y (k) : Submonoid.closure (.range x) := ⟨x k, Submonoid.subset_closure ⟨k, rfl⟩⟩
  have m : (⟨z, hz⟩ : Submonoid.closure (.range x)) ∈ Submonoid.closure (.range y) := by
    have k : z ∈ (Submonoid.closure (.range y)).map (Submonoid.subtype _) := by
      rw [MonoidHom.map_mclosure, ← Set.range_comp]; exact hz
    obtain ⟨_, k, rfl⟩ := k
    exact k
  let _ : CommMonoid (Submonoid.closure (.range x)) := { mul_comm := this.is_comm.comm }
  obtain ⟨n, e⟩ := Submonoid.mem_closure_range_iff_of_fintype.1 m
  replace e := congrArg Subtype.val e
  simp [Fin.prod_univ_four, y] at e
  rw [e, mul_assoc]
  exact h ..

theorem exists_ring {A E : Type} [CommRing A] [Ring E] [Algebra A E] (s : Set E) (c : ∀ x ∈ s, ∀ y ∈ s, Commute x y) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra A S) (π : S →ₐ[A] E), Function.Injective π ∧ s ⊆ .range π ∧
      ∀ P : S → Prop, (∀ x, π x ∈ s → P x) → (∀ m, P (algebraMap A S m)) →
        (∀ x y, P x → P y → P (x + y) ∧ P (x * y)) → ∀ x, P x := by
  have : IsMulCommutative (Algebra.adjoin A s) := Algebra.isMulCommutative_adjoin A fun x a y b => by intros; exact c x a y b
  let _ : CommRing (Algebra.adjoin A s) := { mul_comm := this.is_comm.comm }
  exact ⟨Algebra.adjoin A s, _, inferInstance, Subalgebra.val _, Subtype.val_injective,
    fun x h => ⟨⟨x, Algebra.subset_adjoin h⟩, rfl⟩, fun P u v w x => Algebra.adjoin_induction (p := fun x h => P ⟨x, h⟩)
      (fun _ h => u _ h) v (fun _ _ _ _ a b => (w _ _ a b).1) (fun _ _ _ _ a b => (w _ _ a b).2) x.2⟩

theorem isIntegral_of_add_mul {T B : Type} [CommRing T] [CommRing B] [Algebra T B] {u v : B} (s q : T)
    (a : algebraMap T B s = u + v) (m : algebraMap T B q = u * v) : IsIntegral T u := by
  refine ⟨X ^ 2 - Polynomial.C s * X + Polynomial.C q, by monicity!, ?_⟩
  simp only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, eval₂_pow, a, m]; ring

theorem isIntegral_of_add_comm {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {u v : B} {q : A}
    (uv : u * v = algebraMap A B q) (h : IsIntegral A (u + v)) : IsIntegral A u :=
  isIntegral_trans u (isIntegral_of_add_mul (T := integralClosure A B) (v := v) ⟨u + v, h⟩ (algebraMap A _ q) rfl uv.symm)

theorem isIntegral_of_add {A E : Type} [CommRing A] [Ring E] [Algebra A E] {x y : E} {q : A} (c : Commute x y)
    (e : x * y = algebraMap A E q) (h : IsIntegral A (x + y)) : IsIntegral A x := by
  obtain ⟨S, _, _, π, inj, sub, -⟩ := exists_ring (A := A) {x, y} (by
    rintro _ (rfl | rfl) _ (rfl | rfl); exacts [rfl, c, c.symm, rfl])
  obtain ⟨u, rfl⟩ := sub (.inl rfl)
  obtain ⟨v, rfl⟩ := sub (.inr rfl)
  exact (isIntegral_of_add_comm (v := v) (q := q) (inj (by rwa [map_mul, π.commutes]))
    ((isIntegral_algHom_iff π inj).1 (by rwa [map_add]))).map π

variable [IsDomain R] [CharZero R] [Free R O] [Module.Finite R O]

end ShtukaTheory.Speed
