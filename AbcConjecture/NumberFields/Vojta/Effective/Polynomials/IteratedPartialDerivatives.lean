module
public import AbcConjecture.NumberFields.Vojta.Effective.Defs

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.EffectiveHeightInequalities.Derivatives
open MvPolynomial

section Derivatives
variable {σ R : Type} [CommRing R]

def derivAlong (ℓ : List σ) (P : MvPolynomial σ R) : MvPolynomial σ R :=
  ℓ.foldr (fun i Q => pderiv i Q) P

@[simp] theorem derivAlong_nil (P : MvPolynomial σ R) : derivAlong [] P = P := rfl

@[simp] theorem derivAlong_cons (i : σ) (ℓ : List σ) (P : MvPolynomial σ R) :
    derivAlong (i :: ℓ) P = pderiv i (derivAlong ℓ P) := rfl

theorem le_sum_exponents (m : σ →₀ ℕ) (s : σ) : m s ≤ m.sum fun _ e => e := by
  classical
  by_cases hs : s ∈ m.support
  · exact Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) hs
  · rw [Finsupp.notMem_support_iff.1 hs]
    exact Nat.zero_le _

theorem sum_exponents_add_single (m : σ →₀ ℕ) (i : σ) :
    ((m + Finsupp.single i 1).sum fun _ e => e) = (m.sum fun _ e => e) + 1 := by
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

theorem coeff_ne_zero_of_mem_support_pderiv {i : σ} {P : MvPolynomial σ R}
    {n : σ →₀ ℕ} (hn : n ∈ (pderiv i P).support) : P.coeff (n + Finsupp.single i 1) ≠ 0 := by
  intro h0
  rw [mem_support_iff, coeff_pderiv, h0, zero_mul] at hn
  exact hn rfl

theorem totalDegree_pderiv_lt {i : σ} {P : MvPolynomial σ R} (h : pderiv i P ≠ 0) :
    (pderiv i P).totalDegree < P.totalDegree := by
  have key : ∀ n ∈ (pderiv i P).support, (n.sum fun _ e => e) + 1 ≤ P.totalDegree := by
    intro n hn
    have := le_totalDegree (mem_support_iff.2 (coeff_ne_zero_of_mem_support_pderiv hn))
    rwa [sum_exponents_add_single] at this
  obtain ⟨n, hn⟩ := Finset.nonempty_iff_ne_empty.2 (mt support_eq_empty.1 h)
  have h1 := key n hn
  have : (pderiv i P).totalDegree ≤ P.totalDegree - 1 :=
    Finset.sup_le fun m hm => Nat.le_sub_one_of_lt (key m hm)
  omega

theorem derivAlong_eq_zero_or (ℓ : List σ) (P : MvPolynomial σ R) :
    derivAlong ℓ P = 0 ∨ (derivAlong ℓ P).totalDegree + ℓ.length ≤ P.totalDegree := by
  induction ℓ with
  | nil => exact Or.inr (by simp)
  | cons i ℓ ih =>
    rw [derivAlong_cons, List.length_cons]
    by_cases h : pderiv i (derivAlong ℓ P) = 0
    · exact Or.inl h
    · rcases ih with h0 | ih
      · rw [h0, map_zero] at h
        exact absurd rfl h
      · have := totalDegree_pderiv_lt h
        exact Or.inr (by omega)

theorem totalDegree_derivAlong_le (ℓ : List σ) (P : MvPolynomial σ R) :
    (derivAlong ℓ P).totalDegree ≤ P.totalDegree := by
  rcases derivAlong_eq_zero_or ℓ P with h | h
  · rw [h, totalDegree_zero]
    exact Nat.zero_le _
  · omega

end Derivatives

section Sizes
variable {σ : Type}

def coeffSum (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem bounded_iff {g : ℕ} {P : MvPolynomial σ ℤ} :
    Bounded g P ↔ P.totalDegree ≤ g ∧ coeffSum P ≤ 2 ^ g := Iff.rfl

theorem bounded_mono {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded g P) : Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem coeffSum_pderiv_le (i : σ) (P : MvPolynomial σ ℤ) :
    coeffSum (pderiv i P) ≤ P.totalDegree * coeffSum P := by
  classical
  have hc := fun n (hn : n ∈ (pderiv i P).support) => coeff_ne_zero_of_mem_support_pderiv hn
  calc coeffSum (pderiv i P)
      ≤ ∑ n ∈ (pderiv i P).support, P.totalDegree * (P.coeff (n + Finsupp.single i 1)).natAbs := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [coeff_pderiv, Int.natAbs_mul, mul_comm]
        refine Nat.mul_le_mul_right _ ?_
        have h1 : ((n i : ℤ) + 1).natAbs = n i + 1 := by omega
        have h2 := le_totalDegree (mem_support_iff.2 (hc n hn))
        have h3 := le_sum_exponents n i
        rw [sum_exponents_add_single] at h2
        omega
    _ = P.totalDegree * ∑ n ∈ (pderiv i P).support, (P.coeff (n + Finsupp.single i 1)).natAbs := by
        rw [Finset.mul_sum]
    _ ≤ P.totalDegree * coeffSum P := by
        refine Nat.mul_le_mul_left _ ?_
        rw [← Finset.sum_image (f := fun m => (P.coeff m).natAbs)
          (g := fun n => n + Finsupp.single i 1) fun x _ y _ h => add_right_cancel h]
        refine Finset.sum_le_sum_of_subset fun m hm => ?_
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hm
        exact mem_support_iff.2 (hc n hn)

theorem bounded_derivAlong {g d : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P)
    (hd : P.totalDegree ≤ d) (ℓ : List σ) : Bounded (g + d * ℓ.length) (derivAlong ℓ P) := by
  have key : coeffSum (derivAlong ℓ P) ≤ d ^ ℓ.length * coeffSum P := by
    induction ℓ with
    | nil => simp
    | cons i ℓ ih =>
      calc coeffSum (derivAlong (i :: ℓ) P)
          ≤ (derivAlong ℓ P).totalDegree * coeffSum (derivAlong ℓ P) := coeffSum_pderiv_le _ _
        _ ≤ d * (d ^ ℓ.length * coeffSum P) :=
          Nat.mul_le_mul ((totalDegree_derivAlong_le ℓ P).trans hd) ih
        _ = d ^ (i :: ℓ).length * coeffSum P := by rw [List.length_cons, pow_succ]; ring
  refine ⟨(totalDegree_derivAlong_le ℓ P).trans (hP.1.trans (Nat.le_add_right _ _)), ?_⟩
  calc coeffSum (derivAlong ℓ P) ≤ d ^ ℓ.length * 2 ^ g := key.trans (Nat.mul_le_mul_left _ hP.2)
    _ ≤ (2 ^ d) ^ ℓ.length * 2 ^ g :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _)
    _ = 2 ^ (g + d * ℓ.length) := by rw [← pow_mul, ← pow_add, add_comm]

theorem coeffSum_rename {τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) : coeffSum (rename f P) = coeffSum P := by
  classical
  unfold coeffSum
  rw [support_rename_of_injective hf,
    Finset.sum_image fun x _ y _ h => Finsupp.mapDomain_injective hf h]
  simp only [coeff_rename_mapDomain f hf]

theorem totalDegree_rename_of_injective {τ : Type} {f : σ → τ}
    (hf : Function.Injective f) (P : MvPolynomial σ ℤ) :
    (rename f P).totalDegree = P.totalDegree := by
  classical
  refine le_antisymm (totalDegree_rename_le f P) (Finset.sup_le fun m hm => ?_)
  have hm' : Finsupp.mapDomain f m ∈ (rename f P).support := by
    rw [support_rename_of_injective hf]
    exact Finset.mem_image_of_mem _ hm
  have h := le_totalDegree hm'
  rwa [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)] at h

theorem bounded_rename_iff {τ : Type} {f : σ → τ} (hf : Function.Injective f) {g : ℕ}
    {P : MvPolynomial σ ℤ} : Bounded g (rename f P) ↔ Bounded g P := by
  rw [bounded_iff, bounded_iff, coeffSum_rename hf, totalDegree_rename_of_injective hf]

theorem coeffSum_add_le (P Q : MvPolynomial σ ℤ) :
    coeffSum (P + Q) ≤ coeffSum P + coeffSum Q := by
  classical
  unfold coeffSum
  calc ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs
      ≤ ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset support_add
    _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)
    _ = ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
        rw [Finset.sum_add_distrib,
          ← Finset.sum_subset Finset.subset_union_left fun a _ ha => by
            rw [notMem_support_iff.1 ha, Int.natAbs_zero],
          ← Finset.sum_subset Finset.subset_union_right fun a _ ha => by
            rw [notMem_support_iff.1 ha, Int.natAbs_zero]]

theorem coeffSum_sum_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffSum (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffSum (f i) :=
  Finset.le_sum_of_subadditive coeffSum (by simp [coeffSum]) coeffSum_add_le s f

theorem coeffSum_monomial_one (m : σ →₀ ℕ) : coeffSum (monomial m (1 : ℤ)) = 1 := by
  classical
  simp [coeffSum, support_monomial, coeff_monomial]

end Sizes

section Evaluation
variable {γ σ F : Type} [Field F]

theorem aeval_pderiv_inr (c : γ → F) (s : σ) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval (Sum.elim (fun j => C (c j)) X) (pderiv (Sum.inr s) P) =
      pderiv s (aeval (Sum.elim (fun j => C (c j)) X) P : MvPolynomial σ F) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p q h =>
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, aeval_X, h]
    cases q <;> simp [Pi.single_apply]

theorem aeval_derivAlong_inr (c : γ → F) (ℓ : List σ) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval (Sum.elim (fun j => C (c j)) X) (derivAlong (ℓ.map Sum.inr) P) =
      derivAlong ℓ (aeval (Sum.elim (fun j => C (c j)) X) P : MvPolynomial σ F) := by
  induction ℓ with
  | nil => rfl
  | cons s ℓ ih => rw [List.map_cons, derivAlong_cons, aeval_pderiv_inr, ih, derivAlong_cons]

theorem aeval_aeval_sumElim (c : γ → F) (t : σ → F) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval t (aeval (Sum.elim (fun j => C (c j)) X) P : MvPolynomial σ F) =
      aeval (Sum.elim c t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p q h =>
    rw [map_mul, map_mul, h, map_mul, aeval_X, aeval_X]
    cases q <;> simp

end Evaluation

end AbcNumberFields.V.EffectiveHeightInequalities.Derivatives
