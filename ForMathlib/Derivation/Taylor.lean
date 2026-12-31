import ForMathlib.Derivation.Basic
later_mathlib
attribute [local simp] Module.End.pow_apply

open scoped Nat

namespace Derivation

section Word

variable {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]

def iterateWord (δ : ι → Derivation R A A) (L : List ι) : Module.End R A :=
  (L.map fun l ↦ (δ l : Module.End R A)).prod

@[simp] theorem iterateWord_nil (δ : ι → Derivation R A A) (a : A) : iterateWord δ [] a = a := rfl

@[simp] theorem iterateWord_cons (δ : ι → Derivation R A A) (l : ι) (L : List ι) (a : A) :
    iterateWord δ (l :: L) a = δ l (iterateWord δ L a) := rfl

theorem iterateWord_concat (δ : ι → Derivation R A A) (L : List ι) (l : ι) (a : A) :
    iterateWord δ (L ++ [l]) a = iterateWord δ L (δ l a) := by
  simp [iterateWord]

def IsCommuting (δ : ι → Derivation R A A) : Prop := ∀ i j a, δ i (δ j a) = δ j (δ i a)

theorem IsCommuting.iterateWord_eq_of_perm {δ : ι → Derivation R A A} (h : IsCommuting δ)
    {L L' : List ι} (perm : L.Perm L') : iterateWord δ L = iterateWord δ L' :=
  (perm.map _).prod_eq' <|
    List.pairwise_map.2 (L.pairwise_of_forall fun l l' ↦ LinearMap.ext (h l l'))

inductive IsJet (δ : ι → Derivation R A A) (S : Set A) : ℕ → A → Prop
  | base {a} (m) : a ∈ S → IsJet δ S m a
  | deriv {m a} (j) : IsJet δ S m a → IsJet δ S (m + 1) (δ j a)

abbrev jets (δ : ι → Derivation R A A) (S : Set A) (m : ℕ) : Set A := {a | IsJet δ S m a}

variable {δ : ι → Derivation R A A} {S : Set A}

end Word

variable {K R ι : Type*} [CommRing K] [CommRing R] [Algebra K R]

variable (D : ι → Derivation K R R)

noncomputable def multiIterate (α : ι →₀ ℕ) : Module.End K R := iterateWord D α.toMultiset.toList

@[simp]
theorem multiIterate_zero : multiIterate D 0 = 1 := by
  simp [multiIterate, iterateWord]

variable {D} in
theorem IsCommuting.multiIterate_add_single (hD : IsCommuting D) (α : ι →₀ ℕ) (j : ι) (r : R) :
    multiIterate D (α + Finsupp.single j 1) r = multiIterate D α (D j r) := by
  have perm : (α + Finsupp.single j 1).toMultiset.toList.Perm (α.toMultiset.toList ++ [j]) := by
    simp [← Multiset.coe_eq_coe, ← Multiset.coe_add]
  rw [multiIterate, hD.iterateWord_eq_of_perm perm, iterateWord_concat, multiIterate]

variable [Fintype ι] {E : Type*} [CommRing E] [Algebra K E] (ev : R →ₐ[K] E)

noncomputable def taylor : R →ₗ[K] MvPowerSeries ι E where
  toFun r α := ev (multiIterate D α r) * Ring.inverse (∏ j, ((α j)! : E))
  map_add' r s := by
    simp only [map_add, add_mul]
    rfl
  map_smul' c r := by
    funext α
    change _ = c • (ev (multiIterate D α r) * _)
    simp

theorem coeff_taylor (r : R) (α : ι →₀ ℕ) :
    (taylor D ev r).coeff α = ev (multiIterate D α r) * Ring.inverse (∏ j, ((α j)! : E)) := rfl

theorem constantCoeff_taylor (r : R) : MvPowerSeries.constantCoeff (taylor D ev r) = ev r := by
  simp [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_taylor]

variable {D} [Algebra ℚ E]

theorem _root_.Nat.isUnit_cast_add_one (n : ℕ) : IsUnit (n + 1 : E) := by
  simpa using (Nat.cast_add_one_ne_zero (R := ℚ) n).isUnit.map (algebraMap ℚ E)

theorem _root_.Finsupp.prod_factorial_add_single_one (α : ι →₀ ℕ) (j : ι) :
    ∏ i, ((α + Finsupp.single j 1 : ι →₀ ℕ) i)! = (α j + 1) * ∏ i, (α i)! := by
  classical
  rw [← Fintype.prod_ite_eq' j fun i ↦ α i + 1, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hij : i = j <;> simp [hij, Nat.factorial_succ]

theorem _root_.Finsupp.induction_add_single_one {σ : Type*} {motive : (σ →₀ ℕ) → Prop}
    (zero : motive 0) (add_single : ∀ α j, motive α → motive (α + Finsupp.single j 1))
    (α : σ →₀ ℕ) : motive α := by
  induction α using Finsupp.induction₂ with
  | zero => exact zero
  | add_single j n α _ hn hα =>
    clear hn
    induction n with
    | zero => simpa using hα
    | succ n ih => simpa [add_assoc] using add_single _ j ih

theorem IsCommuting.pderiv_taylor (hD : IsCommuting D) (j : ι) (r : R) :
    CompatibilityTheory.MvPowerSeries.pderiv _ j (taylor D ev r) = taylor D ev (D j r) := by
  ext α
  rw [MvPowerSeries.coeff_pderiv, coeff_taylor, coeff_taylor, hD.multiIterate_add_single,
    ← Nat.cast_prod, Finsupp.prod_factorial_add_single_one]
  push_cast
  rw [Ring.mul_inverse_rev, ← mul_assoc,
    Ring.inverse_mul_cancel_right _ _ (α j).isUnit_cast_add_one]

theorem IsCommuting.taylor_mul (hD : IsCommuting D) (r s : R) :
    taylor D ev (r * s) = taylor D ev r * taylor D ev s := by
  ext α
  induction α using Finsupp.induction_add_single_one generalizing r s with
  | zero => simp [constantCoeff_taylor]
  | add_single α j ih =>
    have coeff_pderiv_eq : (CompatibilityTheory.MvPowerSeries.pderiv _ j (taylor D ev (r * s))).coeff α =
        (CompatibilityTheory.MvPowerSeries.pderiv _ j (taylor D ev r * taylor D ev s)).coeff α := by
      simp only [hD.pderiv_taylor, leibniz, smul_eq_mul, map_add, ih]
    rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv] at coeff_pderiv_eq
    exact (α j).isUnit_cast_add_one.mul_right_cancel coeff_pderiv_eq

theorem IsCommuting.taylor_one (hD : IsCommuting D) : taylor D ev 1 = 1 := by
  have := IsAddTorsionFree.of_module_rat E
  refine MvPowerSeries.pderiv.ext (fun j => ?_) ?_
  · simp [hD.pderiv_taylor]
  · simp [constantCoeff_taylor]

noncomputable def IsCommuting.taylorHom (hD : IsCommuting D) : R →ₐ[K] MvPowerSeries ι E :=
  .ofLinearMap (taylor D ev) (hD.taylor_one ev) (hD.taylor_mul ev)

@[simp]
theorem IsCommuting.taylorHom_apply (hD : IsCommuting D) (r : R) :
    hD.taylorHom ev r = taylor D ev r := rfl

section One

variable {E : Type*} [Field E] [CharZero E] [Algebra K E] (δ : Derivation K R R) (ψ : R →ₐ[K] E)

noncomputable def taylorSeries : R →ₐ[K] PowerSeries E :=
  IsCommuting.taylorHom (D := fun _ : Unit ↦ δ) ψ fun _ _ _ ↦ rfl

theorem coeff_taylorSeries (n : ℕ) (r : R) : (δ.taylorSeries ψ r).coeff n = ψ (δ^[n] r) / n ! := by
  refine (coeff_taylor (fun _ : Unit ↦ δ) ψ r (.single () n)).trans ?_
  simp [multiIterate, iterateWord, pow_apply_eq_iterate, div_eq_mul_inv]

@[simp]
theorem constantCoeff_taylorSeries (r : R) : (δ.taylorSeries ψ r).constantCoeff = ψ r := by
  simpa using δ.coeff_taylorSeries ψ 0 r

end One

end Derivation
