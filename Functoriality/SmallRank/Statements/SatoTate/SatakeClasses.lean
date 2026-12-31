import Functoriality.SmallRank.Statements.SatoTate.Defs
import Functoriality.SmallRank.LFunctions.Asai.DirichletMeans
import Functoriality.SmallRank.AutomorphicForms.SatoTate.TemperedSystem
import Functoriality.SmallRank.RepresentationTheory.BasedRings.IntegerGrading
section
open NumberField Filter Topology Equiv
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
open RamanujanSelberg CyclicBaseChange
structure ExactSatakeClassSystem (ι : Type) (q : ι → ℝ) where
  C : Type
  rk : C → ℕ
  sa : C → ι → Multiset ℂ
  one : C
  dual : C → C
  ten : C → C → Multiset C
  card : ∀ A v, (sa A v).card = rk A ∧ ∀ z ∈ sa A v, ‖z‖ = 1
  pos : ∀ A, 0 < rk A
  one_sa : ∀ v, sa one v = {1}
  dual_sa : ∀ A v, sa (dual A) v = (sa A v).map conj
  tensor_satake : ∀ A B v, (ten A B).bind (sa · v) = tn (sa A v) (sa B v)
  orth : ∀ A B, CyclicBaseChange.A.Mean q (fun v => (sa A v).sum * conj (sa B v).sum) (if A = B then 1 else 0)
structure Loc {R B : Type} [CommRing R] (D : Dat R B) (n : ℕ) (ι : Type) where
  π : B
  deg : B → ℤ
  rk : B → ℕ
  α : ι → Fin n → ℂˣ
  ψ : ι → B → Multiset ℂ
  hπ : D.π = D.b π
  unit : ∀ p i, ‖(α p i : ℂ)‖ = 1
  card : ∀ p ρ, (ψ p ρ).card = rk ρ
  pos : ∀ ρ, 0 < rk ρ
  one : ∀ p, ψ p D.o = {1}
  mul : ∀ p a c, tn (ψ p a) (ψ p c) = (D.b.repr (D.b a * D.b c)).sum fun e m => m.toNat • ψ p e
  ψπ : ∀ p, ψ p π = Finset.univ.val.map fun i => (α p i : ℂ)
  dual : ∀ p a, ψ p (D.d a) = (ψ p a).map conj
  degπ : deg π = 1
  degOne₂ : deg D.o = 0
  degDual : ∀ a, deg (D.d a) = -deg a
  degm : ∀ a c e, D.b.repr (D.b a * D.b c) e ≠ 0 → deg e = deg a + deg c
def Ring : Prop := CyclicBaseChange.A.DirichletMeanRules₂ → ∀ (ι : Type) (q : ι → ℝ) (X : ExactSatakeClassSystem ι q) (n : ℕ) (α : ι → Fin n → ℂˣ) (π : X.C), CyclicBaseChange.A.IsSummableNormSystem q →
  CyclicBaseChange.A.Mean q (fun _ => 1) 1 → (∀ p, X.sa π p = Finset.univ.val.map fun i => (α p i : ℂ)) →
  ∃ (R B : Type) (_ : CommRing R) (D : Dat R B) (L : Loc D n ι) (cl : B → X.C), L.α = α ∧
    (∀ p ρ, L.ψ p ρ = X.sa (cl ρ) p) ∧ (∀ ρ, L.rk ρ = X.rk (cl ρ)) ∧
    ∀ ρ, L.deg ρ = 0 → CyclicBaseChange.A.Mean q (fun p => (L.ψ p ρ).sum) (if ρ = D.o then 1 else 0)
section
variable {n : ℕ} {R B ι : Type} [CommRing R] {D : Dat R B} (L : Loc D n ι) (k : R →+* IntLaurentPolynomialRing n)
def Loc.Hom : Prop := ∀ ρ, mass (k (D.b ρ)) = L.rk ρ ∧ ∀ w, (k (D.b ρ)).coeff w ≠ 0 → ∑ i, w i = L.deg ρ
end
def JacquetShalikaBound₃ (q : ℝ) (a : Multiset ℂ) : Prop := (∀ z ∈ a, z ≠ 0 ∧ ‖z‖ ^ 2 < q ∧ ‖z⁻¹‖ ^ 2 < q) ∧ a.map conj = a.map (·⁻¹)
end SchurFunctorLifts
end
end
section
open NumberField
namespace SchurFunctorLifts
def SatakeParameterUnique : Prop := ∀ (F : Type) [Field F] [NumberField F] (f : RamanujanSelberg.Form F) v a b, RamanujanSelberg.Sat v f.φ a → RamanujanSelberg.Sat v f.φ b → a = b
end SchurFunctorLifts
end
section
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
namespace AutomorphicBasedRingConstruction
open CyclicBaseChange
variable {ι : Type} {q : ι → ℝ} (X : ExactSatakeClassSystem ι q)
def tr (A : X.C) : ι → ℂ := fun v => (X.sa A v).sum
abbrev Alg (ι : Type) := AddMonoidAlgebra (ι → ℂ) ℤ
def β (x : X.C × ℤ) : Alg ι := AddMonoidAlgebra.single x.2 (tr X x.1)
def P (x y : X.C × ℤ) : Multiset (X.C × ℤ) := (X.ten x.1 y.1).map fun E => (E, x.2 + y.2)
def dd (x : X.C × ℤ) : X.C × ℤ := (X.dual x.1, -x.2)
def θ : Alg ι →+* Alg ι := (AddMonoidAlgebra.mapDomainRingHom (ι → ℂ) (negAddMonoidHom : ℤ →+ ℤ)).comp
  (AddMonoidAlgebra.mapRingHom ℤ ((starRingEnd ℂ).compLeft ι))
theorem norm_sum_le (m : Multiset ℂ) (h : ∀ z ∈ m, ‖z‖ = 1) : ‖m.sum‖ ≤ m.card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons, Multiset.card_cons]
    have := ih fun z hz => h z (Multiset.mem_cons_of_mem hz)
    have ha := h a (Multiset.mem_cons_self a s)
    calc ‖a + s.sum‖ ≤ ‖a‖ + ‖s.sum‖ := norm_add_le _ _
      _ ≤ _ := by rw [ha]; push_cast; linarith
theorem bdd (A D : X.C) : CyclicBaseChange.A.Bdd fun v => tr X A v * conj (tr X D v) :=
  ⟨X.rk A * X.rk D, Filter.Eventually.of_forall fun v => by
    rw [norm_mul, Complex.norm_conj]
    have h1 := norm_sum_le _ (X.card A v).2
    have h2 := norm_sum_le _ (X.card D v).2
    rw [(X.card A v).1] at h1; rw [(X.card D v).1] at h2
    exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)⟩
theorem tr_dual (A : X.C) : tr X (X.dual A) = fun v => conj (tr X A v) := by
  funext v; simp only [tr, X.dual_sa, map_multiset_sum]
theorem mean_zero (hB : CyclicBaseChange.A.DirichletMeanRules₂) (hq : CyclicBaseChange.A.IsSummableNormSystem q) (Z : ExactSatakeClassSystem ι q) : CyclicBaseChange.A.Mean q (fun _ => 0) 0 := by
  have := (hB ι q hq).2.2.1 _ _ 0 (Z.orth Z.one Z.one)
  simpa using this
theorem mc (hB : CyclicBaseChange.A.DirichletMeanRules₂) (hq : CyclicBaseChange.A.IsSummableNormSystem q) (S : Multiset (X.C × ℤ)) (D : X.C) (i : ℤ) :
    CyclicBaseChange.A.Mean q (fun v => (S.map fun x => if x.2 = i then tr X x.1 v * conj (tr X D v) else 0).sum)
      (S.count (D, i) : ℂ) := by
  have key := (hB ι q hq).2.2.2.2.2.2.1 (X.C × ℤ) S (fun x v => if x.2 = i then tr X x.1 v * conj (tr X D v) else 0)
    (fun x => if x = (D, i) then 1 else 0) (fun x _ => by
      by_cases h : x.2 = i
      · simp only [h, if_true]
        refine ⟨bdd X _ _, ?_⟩
        have e : (x = (D, i)) ↔ x.1 = D := ⟨fun e => by rw [e], fun e => Prod.ext e h⟩
        simp only [e]; exact X.orth x.1 D
      · simp only [h, if_false]
        refine ⟨⟨0, Filter.Eventually.of_forall fun v => by simp⟩, ?_⟩
        have e : ¬ x = (D, i) := fun e => h (by rw [e])
        simp only [e, if_false]; exact mean_zero hB hq X)
  convert key using 1
  clear key
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.count_cons, Multiset.map_cons, Multiset.sum_cons, ← ih]
    by_cases h : a = (D, i)
    · simp [h]; ring
    · simp [h, Ne.symm h]
theorem coeff_sum (S : Multiset (X.C × ℤ)) (i : ℤ) (D : X.C) (v : ι) :
    ((S.map (β X)).sum.coeff i) v * conj (tr X D v) =
      (S.map fun x => if x.2 = i then tr X x.1 v * conj (tr X D v) else 0).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Pi.add_apply, add_mul, ih,
      Multiset.map_cons, Multiset.sum_cons]
    congr 1
    simp only [β, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> simp
theorem hiC (hB : CyclicBaseChange.A.DirichletMeanRules₂) (hq : CyclicBaseChange.A.IsSummableNormSystem q) (S T : Multiset (X.C × ℤ))
    (h : (S.map (β X)).sum = (T.map (β X)).sum) : S = T := by
  ext x
  have h1 := mc X hB hq S x.1 x.2
  have h2 := mc X hB hq T x.1 x.2
  have e : (fun v => (S.map fun y => if y.2 = x.2 then tr X y.1 v * conj (tr X x.1 v) else 0).sum) =
      (fun v => (T.map fun y => if y.2 = x.2 then tr X y.1 v * conj (tr X x.1 v) else 0).sum) :=
    funext fun v => by rw [← coeff_sum, ← coeff_sum, h]
  rw [e] at h1
  exact_mod_cast (hB ι q hq).2.2.2.2.1 _ _ _ h1 h2
theorem multiset_sum_pi_apply (s : Multiset (ι → ℂ)) (v : ι) : s.sum v = (s.map fun f => f v).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [Multiset.sum_cons, Pi.add_apply, ih, Multiset.map_cons, Multiset.sum_cons]
theorem sum_multisetTensor (a b : Multiset ℂ) : (tn a b).sum = a.sum * b.sum := by
  have hl : ∀ (x : ℂ) (c : Multiset ℂ), (c.map (x * ·)).sum = x * c.sum := fun x c => by
    induction c using Multiset.induction_on with
    | empty => simp
    | cons y c ih => rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.sum_cons, mul_add]
  unfold tn
  rw [Multiset.sum_bind]
  induction a using Multiset.induction_on with
  | empty => simp
  | cons y c ih => rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.sum_cons, hl, add_mul]
theorem sum_satake_tensor_eq_mul (A A' : X.C) (v : ι) :
    ((X.ten A A').map fun E => (X.sa E v).sum).sum = (X.sa A v).sum * (X.sa A' v).sum := by
  rw [← sum_multisetTensor, ← X.tensor_satake, Multiset.sum_bind]
theorem single_sum (k : ℤ) (s : Multiset X.C) :
    (s.map fun E => (AddMonoidAlgebra.single k (tr X E) : Alg ι)).sum = AddMonoidAlgebra.single k (s.map (tr X)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.map_cons, Multiset.sum_cons, AddMonoidAlgebra.single_add]
theorem hP (x y : X.C × ℤ) : β X x * β X y = ((P X x y).map (β X)).sum := by
  simp only [β, P, AddMonoidAlgebra.single_mul_single, Multiset.map_map, Function.comp_def]
  rw [single_sum]
  congr 1
  funext v
  rw [multiset_sum_pi_apply, Multiset.map_map, Pi.mul_apply]
  exact (sum_satake_tensor_eq_mul X _ _ v).symm
theorem hθ (x : X.C × ℤ) : θ (β X x) = β X (dd X x) := by
  simp only [θ, β, dd, RingHom.comp_apply, AddMonoidAlgebra.mapRingHom_single, AddMonoidAlgebra.mapDomainRingHom_apply,
    AddMonoidAlgebra.mapDomain_single, tr_dual]
  rfl
theorem dual_dual_class (hB : CyclicBaseChange.A.DirichletMeanRules₂) (hq : CyclicBaseChange.A.IsSummableNormSystem q) (A : X.C) : X.dual (X.dual A) = A := by
  have h1 := X.orth (X.dual (X.dual A)) (X.dual (X.dual A))
  have h2 := X.orth A (X.dual (X.dual A))
  have e : ∀ v, (X.sa (X.dual (X.dual A)) v).sum = (X.sa A v).sum := fun v => by
    simp [X.dual_sa, Multiset.map_map]
  simp only [e] at h1 h2
  rw [if_pos trivial] at h1
  have := (hB ι q hq).2.2.2.2.1 _ _ _ h1 h2
  by_contra hne
  rw [if_neg (Ne.symm hne)] at this
  exact one_ne_zero this
theorem dual_dual_int_graded (hB : CyclicBaseChange.A.DirichletMeanRules₂) (hq : CyclicBaseChange.A.IsSummableNormSystem q) (x : X.C × ℤ) : dd X (dd X x) = x := by
  simp [dd, dual_dual_class X hB hq]
theorem ho : β X (X.one, 0) = 1 := by
  show AddMonoidAlgebra.single 0 (fun v => (X.sa X.one v).sum) = 1
  simp only [X.one_sa, Multiset.sum_singleton]
  rfl
theorem htr (hB : CyclicBaseChange.A.DirichletMeanRules₂) (hq : CyclicBaseChange.A.IsSummableNormSystem q) (x y : X.C × ℤ) :
    (P X x y).count (X.one, 0) = if y = dd X x then 1 else 0 := by
  obtain ⟨A, i⟩ := x
  obtain ⟨A', j⟩ := y
  have h1 := mc X hB hq (P X (A, i) (A', j)) X.one 0
  have t1 : ∀ v, tr X X.one v = 1 := fun v => by simp [tr, X.one_sa]
  by_cases hij : i + j = 0
  · have h2 := X.orth A (X.dual A')
    have e2 : ∀ v, conj (X.sa (X.dual A') v).sum = (X.sa A' v).sum := fun v => by
      rw [X.dual_sa, ← map_multiset_sum, Complex.conj_conj]
    simp only [e2] at h2
    have e : (fun v => ((P X (A, i) (A', j)).map fun x => if x.2 = 0 then tr X x.1 v * conj (tr X X.one v) else 0).sum) =
        fun v => (X.sa A v).sum * (X.sa A' v).sum := funext fun v => by
      simp only [P, Multiset.map_map, Function.comp_def, hij, if_true, t1, map_one, mul_one]
      exact sum_satake_tensor_eq_mul X A A' v
    rw [e] at h1
    have := (hB ι q hq).2.2.2.2.1 _ _ _ h1 h2
    by_cases hA : A = X.dual A'
    · rw [if_pos hA] at this
      rw [if_pos (Prod.ext (by simp [dd, hA, dual_dual_class X hB hq]) (by simp [dd]; omega))]
      exact_mod_cast this
    · rw [if_neg hA] at this
      rw [if_neg (fun e => hA (by simp [dd, Prod.ext_iff] at e; rw [e.1, dual_dual_class X hB hq]))]
      exact_mod_cast this
  · have e : (fun v => ((P X (A, i) (A', j)).map fun x => if x.2 = 0 then tr X x.1 v * conj (tr X X.one v) else 0).sum) =
        fun _ => 0 := funext fun v => by
      simp [P, Multiset.map_map, hij]
    rw [e] at h1
    have := (hB ι q hq).2.2.2.2.1 _ _ _ h1 (mean_zero hB hq X)
    rw [if_neg (fun e => hij (by simp [dd, Prod.ext_iff] at e; omega))]
    exact_mod_cast this
end AutomorphicBasedRingConstruction
end SchurFunctorLifts
end
end
