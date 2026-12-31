import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.DecompositionAndGeometricGroups
import Functoriality.SmallRank.Assembly.GaloisComparison.CentreMap
import Functoriality.SmallRank.GroupTheory.LarsenPink.RootElements
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.DiagonalTraceField
section

open scoped Matrix Pointwise Classical commutatorElement
open Matrix

noncomputable section
namespace DworkFamily.M.MonodromyDecompositionGroup

section frob
variable {m p : ℕ} [Fact p.Prime] (k : Type) [Field k] [CharP k p]

def Fr (m p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] : GL (Fin m) k →* GL (Fin m) k :=
  Matrix.GeneralLinearGroup.map (frobenius k p)

variable {k}

lemma fr_val (g : GL (Fin m) k) (i j : Fin m) : (Fr m p k g).val i j = g.val i j ^ p := rfl

lemma mem_fix {g : GL (Fin m) k} : g ∈ LarsenPink.fix (Fr m p k) ↔ HasFrobeniusFixedEntries p g := by
  constructor
  · intro h i j
    have h1 : Fr m p k g = g := h
    rw [← fr_val, h1]
  · intro h
    exact Units.ext (Matrix.ext fun i j => by rw [MonoidHom.id_apply, fr_val]; exact h i j)

lemma kind_fr : LarsenPink.Kind (p ^ 1) (Fr m p k) := Or.inl fun g => by
  ext i j
  rw [fr_val, pow_one]
  rfl

lemma det_tot : (Matrix.mvPolynomialX (Fin m) (Fin m) k).det.totalDegree ≤ m := by
  rw [Matrix.det_apply]
  refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun σ _ => ?_)
  have h1 : (∏ i, Matrix.mvPolynomialX (Fin m) (Fin m) k (σ i) i).totalDegree ≤ m := by
    refine (MvPolynomial.totalDegree_finset_prod _ _).trans ?_
    simp [Matrix.mvPolynomialX_apply, MvPolynomial.totalDegree_X]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, one_smul]; exact h1
  · rw [h, Units.neg_smul, one_smul, MvPolynomial.totalDegree_neg]; exact h1

lemma frobenius_fixedPoints_property_of_lt (hp : 4 * m ^ 2 + m < p) : LarsenPinkRootElements.IsGenericSubgroup (LarsenPink.fix (Fr m p k)) := by
  intro R d hd hR h0
  have hpp : p.Prime := Fact.out
  let f : ZMod p →+* k := ZMod.castHom (dvd_refl p) k
  let S : Finset k := Finset.univ.image f
  have hS : S.card = p := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, ZMod.card]
  have hSp : ∀ x ∈ S, x ^ p = x := fun x hx => by
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
    rw [← map_pow, ZMod.pow_card]
  have hD0 := Matrix.det_mvPolynomialX_ne_zero (Fin m) k
  have hdeg : ∀ i, (R * (Matrix.mvPolynomialX (Fin m) (Fin m) k).det).degreeOf i < S.card := fun i => by
    have h1 := MvPolynomial.degreeOf_le_totalDegree (R * (Matrix.mvPolynomialX (Fin m) (Fin m) k).det) i
    have h2 := MvPolynomial.totalDegree_mul R (Matrix.mvPolynomialX (Fin m) (Fin m) k).det
    have h3 := hR.totalDegree_le
    have h4 := det_tot (m := m) (k := k)
    rw [hS]
    omega
  have Q0 := MvPolynomial.eq_zero_of_eval_zero_at_prod_finset _ (fun _ => S) hdeg fun x hx => by
    let M : Matrix (Fin m) (Fin m) k := Matrix.of fun i j => x (i, j)
    have hdet : MvPolynomial.eval x (Matrix.mvPolynomialX (Fin m) (Fin m) k).det = M.det := by
      rw [RingHom.map_det]
      congr 1
      ext i j
      simp [M, Matrix.mvPolynomialX_apply]
    rw [map_mul, hdet]
    by_cases h : M.det = 0
    · rw [h, mul_zero]
    · have := h0 (Matrix.GeneralLinearGroup.mkOfDetNeZero M h) (mem_fix.2 fun i j => hSp _ (hx (i, j)))
      have e : LarsenPink.ev (Matrix.GeneralLinearGroup.mkOfDetNeZero M h).val R = MvPolynomial.eval x R := by
        rw [LarsenPink.ev, MvPolynomial.aeval_eq_eval]
        rfl
      rw [e] at this
      rw [this, zero_mul]
  exact (mul_eq_zero.1 Q0).resolve_right hD0

lemma exists_isTransvection_fixed_frobeniusGL (hm : 2 ≤ m) : ∃ g ∈ LarsenPink.fix (Fr m p k), LarsenPinkRootElements.IsTransvection g := by
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let v : Fin m → k := Pi.single i0 1
  let φ : Fin m → k := Pi.single i1 1
  have hdot : φ ⬝ᵥ v = 0 := by simp [φ, v, hne.symm]
  obtain ⟨g, hg⟩ := LarsenPinkRootElements.Simp.tvU (y := vecMulVec v φ) ⟨v, φ, hdot, rfl⟩
  refine ⟨g, mem_fix.2 fun i j => ?_, ?_⟩
  · rw [hg, Matrix.add_apply, Matrix.vecMulVec_apply, add_pow_char, mul_pow, Matrix.one_apply]
    have h1 : ∀ a : Fin m, ∀ b : Fin m, ((Pi.single a 1 : Fin m → k) b) ^ p = (Pi.single a 1 : Fin m → k) b := by
      intro a b
      by_cases h : b = a
      · subst h; simp
      · simp [Pi.single_apply, h, (Fact.out : p.Prime).ne_zero]
    rw [h1 i0 i, h1 i1 j]
    by_cases h : i = j
    · simp [h]; rfl
    · simp [h, (Fact.out : p.Prime).ne_zero]; rfl
  · refine ⟨?_, v, φ, hdot, by rw [hg, add_sub_cancel_left]⟩
    rw [hg, add_sub_cancel_left]
    intro h
    have := congrFun (congrFun h i0) i1
    simp [Matrix.vecMulVec_apply, v, φ] at this

lemma mem_special_fixed_frobeniusGL_iff {g : GL (Fin m) k} : g ∈ LarsenPinkRootElements.SpecialFixedSubgroup (Fr m p k) ↔ HasFrobeniusFixedEntries p g ∧ g.val.det = 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨mem_fix.1 h1, ?_⟩
    have : Matrix.GeneralLinearGroup.det g = 1 := h2
    exact congrArg Units.val this
  · rintro ⟨h1, h2⟩
    exact ⟨mem_fix.2 h1, Units.ext h2⟩

lemma isTransvection_pow_char {g : GL (Fin m) k} (hm : 1 ≤ m) (h : LarsenPinkRootElements.IsTransvection g) : g ^ p = 1 := by
  obtain ⟨-, v, φ, hd, hω⟩ := h
  have hpp : p.Prime := Fact.out
  haveI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have sq : (g.val - 1) * (g.val - 1) = 0 := by
    rw [hω, Matrix.vecMulVec_mul_vecMulVec, hd]
    simp
  have e : g.val = 1 + (g.val - 1) := by abel
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one, e, add_pow_char_of_commute _ (Commute.one_left _), one_pow]
  have : (g.val - 1) ^ p = 0 := by
    obtain ⟨q, hq⟩ : ∃ q, p = q + 2 := ⟨p - 2, by have := hpp.two_le; omega⟩
    rw [hq, pow_add, pow_two, sq, mul_zero]
  simp [add_sub_cancel_left, this]

end frob
end DworkFamily.M.MonodromyDecompositionGroup
end
end
section

open scoped Matrix Pointwise Classical commutatorElement
open Matrix

noncomputable section
namespace DworkFamily.M.MonodromyDecompositionGroup

section sc
variable {m : ℕ} {k : Type} [Field k]

lemma smul_val (c : kˣ) (g : GL (Fin m) k) : (c • g).val = (c : k) • g.val := rfl

lemma smul_mul_smul' (c c' : kˣ) (g g' : GL (Fin m) k) : (c • g) * (c' • g') = (c * c') • (g * g') := by
  apply Units.ext
  simp only [Units.val_mul, smul_val, Units.val_mul, smul_mul_smul_comm]

lemma smul_inv' (c : kˣ) (g : GL (Fin m) k) : (c • g)⁻¹ = c⁻¹ • g⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [smul_mul_smul', mul_inv_cancel, mul_inv_cancel, one_smul]

lemma comm_smul (c c' : kˣ) (g g' : GL (Fin m) k) : ⁅c • g, c' • g'⁆ = ⁅g, g'⁆ := by
  rw [commutatorElement_def, commutatorElement_def, smul_inv', smul_inv', smul_mul_smul',
    smul_mul_smul', smul_mul_smul']
  have : c * c' * c⁻¹ * c'⁻¹ = 1 := by
    rw [mul_comm c c', mul_inv_cancel_right, mul_inv_cancel]
  rw [this, one_smul]

lemma smul_one_comm (c : kˣ) (g : GL (Fin m) k) : (c • (1 : GL (Fin m) k)) * g = g * (c • 1) := by
  apply Units.ext
  simp [smul_val]

lemma center_smul (hm : 0 < m) {g : GL (Fin m) k} (h : g ∈ Subgroup.center (GL (Fin m) k)) :
    ∃ c : kˣ, g = c • 1 := by
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨a, ha⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1 h
  have a0 : a ≠ 0 := by
    rintro rfl
    have h1 : g.val = 0 := by rw [← ha]; simp
    exact g.ne_zero h1
  refine ⟨Units.mk0 a a0, Units.ext ?_⟩
  rw [smul_val, ← ha]
  ext i j
  simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]

lemma rat_smul {p : ℕ} {c : kˣ} {g : GL (Fin m) k} (hc : (c : k) ^ p = c) (h : HasFrobeniusFixedEntries p g) :
    HasFrobeniusFixedEntries p (c • g) := fun i j => by
  rw [smul_val, Matrix.smul_apply, smul_eq_mul, mul_pow, hc, h i j]

end sc

section fr
variable {n p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]

abbrev G1 (n p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] : Type :=
  LarsenPinkRootElements.SpecialFixedSubgroup (Fr n p k) ⧸ Subgroup.center (LarsenPinkRootElements.SpecialFixedSubgroup (Fr n p k))

end fr

lemma pow_prime_one {G : Type} [Group G] [Finite G] {l : ℕ} (hc : Nat.card G < l) (hl : l.Prime)
    {x : G} (hx : x ^ l = 1) : x = 1 := by
  have h1 := orderOf_dvd_of_pow_eq_one hx
  rcases (Nat.dvd_prime hl).1 h1 with h | h
  · exact orderOf_eq_one_iff.1 h
  · have h2 := Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard x)
    omega

lemma kill {n l : ℕ} [Fact l.Prime] {k : Type} [Field k] [IsAlgClosed k] [CharP k l] {E : Type} [Group E]
    {G₁ : Type} [Group G₁] [Finite G₁] (hc : Nat.card G₁ < l) (hn3 : 3 ≤ n) (hl : 23 ≤ l)
    (Y : E →* GL (Fin n) k) (f : E →* G₁)
    (hK : ∀ e, Y e ∈ Subgroup.center (GL (Fin n) k) → f e = 1)
    (b1 : ∀ e, ∃ c : kˣ, HasFrobeniusFixedEntries l (c • Y e))
    (b2 : ∀ h : GL (Fin n) k, HasFrobeniusFixedEntries l h → h.val.det = 1 → ∃ e, Y e = h) (a b : E) : f ⁅a, b⁆ = 1 := by
  have hlp : l.Prime := Fact.out
  have gen := LarsenPinkRootElements.transvectionGeneration_holds n l 1 k (Fr n l k) hn3 hlp (by simpa using hl) kind_fr
  have hcl : Subgroup.closure {g | g ∈ LarsenPink.fix (Fr n l k) ∧ LarsenPinkRootElements.IsTransvection g} ≤ f.ker.map Y :=
    (Subgroup.closure_le _).2 (by
      rintro t ⟨ht, tv⟩
      have hdet : t.val.det = 1 := by
        have := LarsenPinkRootElements.Simp.det_one_add_eq_one tv.2
        rwa [add_sub_cancel] at this
      obtain ⟨e, rfl⟩ := b2 t (mem_fix.1 ht) hdet
      have h1 : Y e ^ l = 1 := isTransvection_pow_char (by omega) tv
      have h2 : Y (e ^ l) ∈ Subgroup.center (GL (Fin n) k) := by
        rw [map_pow, h1]; exact one_mem _
      have h3 : f e ^ l = 1 := by rw [← map_pow]; exact hK _ h2
      exact ⟨e, pow_prime_one hc hlp h3, rfl⟩)
  obtain ⟨ca, ha⟩ := b1 a
  obtain ⟨cb, hb⟩ := b1 b
  have e1 : Y ⁅a, b⁆ = ⁅ca • Y a, cb • Y b⁆ := by rw [comm_smul, map_commutatorElement]
  have hS : Y ⁅a, b⁆ ∈ LarsenPinkRootElements.SpecialFixedSubgroup (Fr n l k) := by
    show Y ⁅a, b⁆ ∈ LarsenPink.fix (Fr n l k) ⊓ Matrix.GeneralLinearGroup.det.ker
    refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
    · rw [e1, commutatorElement_def]
      have m1 := mem_fix.2 ha
      have m2 := mem_fix.2 hb
      exact mul_mem (mul_mem (mul_mem m1 m2) (inv_mem m1)) (inv_mem m2)
    · rw [MonoidHom.mem_ker, map_commutatorElement, map_commutatorElement,
        commutatorElement_eq_one_iff_mul_comm, mul_comm]
  obtain ⟨g, hg, e2⟩ := hcl (gen hS)
  have h3 : Y (g⁻¹ * ⁅a, b⁆) ∈ Subgroup.center (GL (Fin n) k) := by
    rw [map_mul, map_inv, e2, inv_mul_cancel]; exact one_mem _
  have h4 := hK _ h3
  rw [map_mul, map_inv, show f g = 1 from hg, inv_one, one_mul] at h4
  exact h4

end DworkFamily.M.MonodromyDecompositionGroup
end
end
section

open scoped Matrix Pointwise Classical commutatorElement
open Matrix

noncomputable section
namespace DworkFamily.M.MonodromyDecompositionGroup

section sf
variable {n p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]

lemma special_fixed_frobeniusGL_simple_and_center [IsAlgClosed k] (hn3 : 3 ≤ n) (hp : 4 * n ^ 2 + n + 23 < p) :
    Finite (LarsenPinkRootElements.SpecialFixedSubgroup (Fr n p k)) ∧ ⁅LarsenPinkRootElements.SpecialFixedSubgroup (Fr n p k), LarsenPinkRootElements.SpecialFixedSubgroup (Fr n p k)⁆ = LarsenPinkRootElements.SpecialFixedSubgroup (Fr n p k) ∧
      IsSimpleGroup (G1 n p k) ∧ ∀ g : LarsenPinkRootElements.SpecialFixedSubgroup (Fr n p k), g ∈ Subgroup.center (LarsenPinkRootElements.SpecialFixedSubgroup (Fr n p k)) →
        (g : GL (Fin n) k) ∈ Subgroup.center _ :=
  LarsenPinkRootElements.simp LarsenPinkRootElements.transvectionGeneration_holds n p 1 k (Fr n p k) hn3 Fact.out (by rw [pow_one]; omega) kind_fr
    (frobenius_fixedPoints_property_of_lt (by omega)) (exists_isTransvection_fixed_frobeniusGL (by omega))

end sf

end DworkFamily.M.MonodromyDecompositionGroup
end
end
section

open scoped Matrix Pointwise Classical commutatorElement
open Matrix

noncomputable section
namespace DworkFamily.F.BigMonodromyFqLemmas
open DworkFamily.M DworkFamily.M.MonodromyDecompositionGroup

section frob
variable {m p f : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]

def IterateFrobeniusGL (m p f : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] : GL (Fin m) k →* GL (Fin m) k :=
  Matrix.GeneralLinearGroup.map (iterateFrobenius k p f)

lemma iterateFrobeniusGL_val (g : GL (Fin m) k) (i j : Fin m) : (IterateFrobeniusGL m p f k g).val i j = g.val i j ^ (p ^ f) := rfl

lemma mem_fix_Fq_iff_ratM {g : GL (Fin m) k} : g ∈ LarsenPink.fix (IterateFrobeniusGL m p f k) ↔ HasFrobeniusFixedEntries (p ^ f) g := by
  constructor
  · intro h i j
    have h1 : IterateFrobeniusGL m p f k g = g := h
    rw [← iterateFrobeniusGL_val, h1]
  · intro h
    exact Units.ext (Matrix.ext fun i j => by rw [MonoidHom.id_apply, iterateFrobeniusGL_val]; exact h i j)

lemma kind_iterateFrobeniusGL : LarsenPink.Kind (p ^ f) (IterateFrobeniusGL m p f k) := Or.inl fun g => by
  ext i j
  rw [iterateFrobeniusGL_val]
  rfl

omit [Fact p.Prime] [CharP k p] in
lemma rat_pow {g : GL (Fin m) k} (h : HasFrobeniusFixedEntries p g) : HasFrobeniusFixedEntries (p ^ f) g := fun i j => by
  induction f with
  | zero => simp
  | succ f ih => rw [pow_succ, pow_mul, ih, h i j]

lemma exists_isTransvection_fixed_iterateFrobeniusGL (hm : 2 ≤ m) : ∃ g ∈ LarsenPink.fix (IterateFrobeniusGL m p f k), LarsenPinkRootElements.IsTransvection g := by
  obtain ⟨g, hg, tv⟩ := exists_isTransvection_fixed_frobeniusGL (p := p) (k := k) hm
  exact ⟨g, mem_fix_Fq_iff_ratM.2 (rat_pow (mem_fix.1 hg)), tv⟩

lemma mem_special_fixed_iterateFrobeniusGL_iff {g : GL (Fin m) k} : g ∈ LarsenPinkRootElements.SpecialFixedSubgroup (IterateFrobeniusGL m p f k) ↔ HasFrobeniusFixedEntries (p ^ f) g ∧ g.val.det = 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨mem_fix_Fq_iff_ratM.1 h1, ?_⟩
    have : Matrix.GeneralLinearGroup.det g = 1 := h2
    exact congrArg Units.val this
  · rintro ⟨h1, h2⟩
    exact ⟨mem_fix_Fq_iff_ratM.2 h1, Units.ext h2⟩

lemma card_special_fixed_iterateFrobeniusGL_le (hf : 0 < f) : Nat.card (LarsenPinkRootElements.SpecialFixedSubgroup (IterateFrobeniusGL m p f k)) ≤ (p ^ f) ^ m ^ 2 := by
  have hpp : p.Prime := Fact.out
  have hq : 1 < p ^ f := Nat.one_lt_pow hf.ne' hpp.one_lt
  have P0 := FiniteField.X_pow_card_sub_X_ne_zero k hq
  let R : Finset k := (Polynomial.X ^ (p ^ f) - Polynomial.X : Polynomial k).roots.toFinset
  have hR : R.card ≤ p ^ f := by
    refine (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ?_)
    rw [FiniteField.X_pow_card_sub_X_natDegree_eq k hq]
  have hm : ∀ x : k, x ^ (p ^ f) = x → x ∈ R := fun x hx => by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots P0]
    simp [Polynomial.IsRoot, hx]
  let ι : LarsenPinkRootElements.SpecialFixedSubgroup (IterateFrobeniusGL m p f k) → (Fin m × Fin m → R) := fun g ij =>
    ⟨g.1.val ij.1 ij.2, hm _ ((mem_special_fixed_iterateFrobeniusGL_iff.1 g.2).1 ij.1 ij.2)⟩
  have hι : Function.Injective ι := fun a b e => Subtype.ext (Units.ext (Matrix.ext fun i j =>
    congrArg Subtype.val (congrFun e (i, j))))
  refine (Nat.card_le_card_of_injective ι hι).trans ?_
  rw [Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_coe]
  simp only [Nat.card_prod, Nat.card_fin]
  rw [sq]
  exact Nat.pow_le_pow_left hR _
end frob

section comm
variable {m : ℕ} {k : Type} [Field k] {E : Type} [Group E]

lemma comm_in (F' : GL (Fin m) k →* GL (Fin m) k) (Y : E →* GL (Fin m) k)
    (a1 : ∀ e, ∃ c : kˣ, c • Y e ∈ LarsenPink.fix F') {d : E} (hd : d ∈ commutator E) : Y d ∈ LarsenPinkRootElements.SpecialFixedSubgroup F' := by
  have hle : commutator E ≤ (LarsenPinkRootElements.SpecialFixedSubgroup F').comap Y := by
    refine Subgroup.commutator_le.2 fun a _ b _ => ?_
    obtain ⟨ca, ha⟩ := a1 a
    obtain ⟨cb, hb⟩ := a1 b
    have e1 : Y ⁅a, b⁆ = ⁅ca • Y a, cb • Y b⁆ := by rw [comm_smul, map_commutatorElement]
    show Y ⁅a, b⁆ ∈ LarsenPink.fix F' ⊓ Matrix.GeneralLinearGroup.det.ker
    refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
    · rw [e1, commutatorElement_def]
      exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)
    · rw [MonoidHom.mem_ker, map_commutatorElement, map_commutatorElement,
        commutatorElement_eq_one_iff_mul_comm, mul_comm]
  exact hle hd

lemma comm_surj {S : Subgroup (GL (Fin m) k)} (hS : ⁅S, S⁆ = S) (Y : E →* GL (Fin m) k)
    (a2 : ∀ h ∈ S, ∃ e, Y e = h) {h : GL (Fin m) k} (hh : h ∈ S) : ∃ d ∈ commutator E, Y d = h := by
  have hle : ⁅S, S⁆ ≤ (commutator E).map Y := by
    refine Subgroup.commutator_le.2 fun g₁ h₁ g₂ h₂ => ?_
    obtain ⟨a, rfl⟩ := a2 g₁ h₁
    obtain ⟨b, rfl⟩ := a2 g₂ h₂
    exact ⟨⁅a, b⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b),
      map_commutatorElement Y a b⟩
  rw [hS] at hle
  obtain ⟨d, hd, e⟩ := hle hh
  exact ⟨d, hd, e⟩
end comm

end DworkFamily.F.BigMonodromyFqLemmas
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.F.BigMonodromyFqLemmas
open DworkFamily.M DworkFamily.M.MonodromyDecompositionGroup

lemma not_dvd' {N p f : ℕ} (hp : p.Prime) (hf : 0 < f) (h : p ^ f ≡ 1 [MOD N]) : ¬ p ∣ N := fun hd => by
  have h1 : p ∣ 1 := (Nat.ModEq.dvd_iff h hd).1 (dvd_pow_self p hf.ne')
  exact hp.one_lt.ne' (Nat.dvd_one.1 h1)

end DworkFamily.F.BigMonodromyFqLemmas
end
end
