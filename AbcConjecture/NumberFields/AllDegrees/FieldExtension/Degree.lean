import AbcConjecture.NumberFields.AllDegrees.ScalarExtension
import AbcConjecture.Foundations.Places.Volume.Elements
import AbcConjecture.Foundations.Places.DegreeExistence.InvariantDegree.Elements

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations NumberField Module UniformInequality

namespace DegreeOverProof

section TwistedKernelSorting
variable {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ n : Type} [DecidableEq n]

theorem act_amplify [Fintype ι] [Fintype n] (t : Matrix κ ι ℤ) (y : ι × n → W) :
    act W (intCastMatrix₂ R (amplify n t)) y = fun p => act W (intCastMatrix₂ R t) (fun i => y (i, p.2)) p.1 := by
  funext p
  rw [act_apply, act_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single p.2 (fun c _ hc => by simp [intCastMatrix₂, amplify, Ne.symm hc]) (by simp)]
  simp [intCastMatrix₂, amplify]

theorem amplify_selection (f : κ → ι) : amplify n (sel ℤ f) = sel ℤ (Prod.map f id : κ × n → ι × n) := by
  funext ⟨k, a⟩ ⟨i, c⟩
  simp only [amplify, sel, Matrix.of_apply, Prod.map_apply, id, Prod.mk.injEq]
  by_cases h₁ : a = c <;> by_cases h₂ : i = f k <;> simp [h₁, h₂, eq_comm]

theorem amplify_permMatrix (e : ι ≃ κ) : amplify n (bijectionMatrix ℤ e) = bijectionMatrix ℤ (e.prodCongr (Equiv.refl n)) := by
  funext ⟨k, a⟩ ⟨i, c⟩
  simp only [amplify, bijectionMatrix, Matrix.of_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Prod.mk.injEq]
  by_cases h₁ : a = c <;> by_cases h₂ : e i = k <;> simp_all [eq_comm]
end TwistedKernelSorting

section Regular
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽) {ι κ : Type}

theorem regular_castMatrix (t : Matrix κ ι ℤ) : regular b (intCastMatrix₂ 𝔽 t) = intCastMatrix₂ ℚ (amplify n t) := by
  funext k i
  have h : ((t k.1 i.1 : ℤ) : 𝔽) = algebraMap ℚ 𝔽 (t k.1 i.1) := by simp
  simp only [regular, intCastMatrix₂, Matrix.of_apply, Matrix.map_apply, amplify]
  rw [h, AlgHom.commutes, Matrix.algebraMap_matrix_apply]
  by_cases hk : k.2 = i.2 <;> simp [hk]

theorem castMatrix_selection (R : Type) [CommRing R] (f : κ → ι) : intCastMatrix₂ R (sel ℤ f) = sel R f := selectionMatrix_map₄ (Int.castRingHom R) f

theorem castMatrix_permMatrix (R : Type) [CommRing R] (e : ι ≃ κ) : intCastMatrix₂ R (bijectionMatrix ℤ e) = bijectionMatrix R e := by
  funext k i; simp [intCastMatrix₂, bijectionMatrix, apply_ite (Int.cast : ℤ → R)]

theorem regular_selection (f : κ → ι) : regular b (sel 𝔽 f) = sel ℚ (Prod.map f id : κ × n → ι × n) := by
  rw [← castMatrix_selection, regular_castMatrix, amplify_selection, castMatrix_selection]

end Regular

section Stable
variable {A : Arith} {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽}
  {N : FiniteLengthSystem.{0} 𝔽} (st : IsStablePart b A.M N) {ι κ : Type} [Fintype ι] [Fintype κ]
include st

theorem e_oplus (S : N.Sub ι) (S' : N.Sub κ) :
    st.e (ι ⊕ κ) (S.oplus S') =
      Arith.perm (Equiv.sumProdDistrib ι κ n).symm (Arith.subDirectSum (st.e ι S) (st.e κ S')) := by
  have h : (S.oplus S' : N.Sub (ι ⊕ κ)) = S.comap (sel 𝔽 Sum.inl) ⊓ S'.comap (sel 𝔽 Sum.inr) :=
    PP.Sub.ext_mem fun x => by
      simp only [PP.Sub.mem_oplus, PP.Sub.mem_inf, PP.Sub.mem_comap, act_sel_apply_eq_comp]; rfl
  rw [h, map_inf, st.comap, st.comap, regular_selection, regular_selection]
  refine PP.Sub.ext_mem fun x => ?_
  simp only [PP.Sub.mem_inf, PP.Sub.mem_comap, act_sel_apply_eq_comp, IntegerMatrixVolume.mem_perm, PP.Sub.mem_oplus]
  rfl

end Stable

theorem torsion_projLeft_perm {A : Arith} {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n] [DecidableEq n]
    (X : A.M.Sub ((ι ⊕ κ) × n)) :
    A.tau (fstProjMatrix (ι × n) (κ × n)) (Arith.perm (Equiv.sumProdDistrib ι κ n) X) = A.tau (amplify n (fstProjMatrix ι κ)) X := by
  have h : (amplify n (fstProjMatrix ι κ)).submatrix (Equiv.refl (ι × n)).symm (Equiv.sumProdDistrib ι κ n).symm =
      fstProjMatrix (ι × n) (κ × n) := by
    funext ⟨i, a⟩ q
    rcases q with ⟨i', c⟩ | ⟨k, c⟩
    · by_cases h₁ : a = c <;> by_cases h₂ : i' = i <;> simp_all [amplify, fstProjMatrix, eq_comm]
    · simp [amplify, fstProjMatrix]
  rw [← h]
  exact InvariantDegree.tau_perm _ _ _ _

section Numbers
variable {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n] [DecidableEq n]

theorem supNorm_amplify [Nonempty n] (g : Matrix κ ι ℤ) : supNorm (amplify n g) = supNorm g := by
  refine le_antisymm (Finset.sup_le fun p _ => ?_) (Finset.sup_le fun p _ => ?_)
  · simp only [amplify, Matrix.of_apply]
    split_ifs
    · exact Finset.le_sup (f := fun p : κ × ι => (g p.1 p.2).natAbs) (Finset.mem_univ (p.1.1, p.2.1))
    · simp
  · obtain ⟨c⟩ := ‹Nonempty n›
    refine Finset.le_sup_of_le (f := fun p : (κ × n) × (ι × n) => (amplify n g p.1 p.2).natAbs)
      (Finset.mem_univ ((p.1, c), (p.2, c))) ?_
    simp [amplify]

omit [Fintype κ] in
theorem mulVec_amplify (g : Matrix κ ι ℤ) (v : ι × n → ℤ) (k : κ) (a : n) :
    (amplify n g).mulVec v (k, a) = g.mulVec (fun i => v (i, a)) k := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, amplify, ite_mul]

omit [Fintype κ] in
theorem amplify_injective {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    Function.Injective (amplify n g).mulVec := by
  intro v w h
  funext ⟨i, a⟩
  have h' : g.mulVec (fun i => v (i, a)) = g.mulVec (fun i => w (i, a)) := funext fun k => by
    rw [← mulVec_amplify, ← mulVec_amplify, h]
  exact congrFun (hg h') i

theorem sumLogRowSupport_amplify (g : Matrix κ ι ℤ) : sumLogRowSupport (amplify n g) = Fintype.card n * sumLogRowSupport g := by
  classical
  have hc : ∀ k a, (Finset.univ.filter fun q : ι × n => amplify n g (k, a) q ≠ 0).card =
      (Finset.univ.filter fun i => g k i ≠ 0).card := by
    intro k a
    refine Finset.card_nbij' Prod.fst (fun i => (i, a)) ?_ ?_ ?_ ?_
    · rintro ⟨i, c⟩ h
      by_cases hc : a = c <;> simp_all [amplify]
    · intro i h
      simp_all [amplify]
    · rintro ⟨i, c⟩ h
      by_cases hc : a = c <;> simp_all [amplify]
    · intro i _
      rfl
  unfold sumLogRowSupport
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
end Numbers

section Built
variable {A : Arith} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  {B : ArithOver A 𝔽} (built : IsBuiltOn (ω := ω) B) {ι κ : Type} [Fintype ι] [Fintype κ]
include built

theorem extendedTorsion_ne_top (d : Degree A) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) (hS : B.Word S) : B.extendedTorsion t S ≠ ∞ := by
  have h := d.summable (amplify (Fin (finrank ℚ 𝔽)) t) (built.st.e ι S) (built.word ι S hS)
  have hd : (finrank ℚ 𝔽 : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽)).ne'
  have e : A.eTotalTorsion (amplify (Fin (finrank ℚ 𝔽)) t) (built.st.e ι S) = finrank ℚ 𝔽 * B.extendedTorsion t S := by
    simp only [Arith.eTotalTorsion, ← built.tau, ArithOver.extendedTorsion, ← ENNReal.tsum_mul_left]
    congr 1
    funext ℓ
    ring
  intro htop
  rw [e, htop, ENNReal.mul_top hd] at h
  exact h rfl
end Built

section Integral
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {n : Type} [Fintype n] [DecidableEq n] (ω : Basis n ℤ (𝓞 𝔽))
  {ι κ : Type} [Fintype ι]

def regularInt (g : Matrix κ ι (𝓞 𝔽)) : Matrix (κ × n) (ι × n) ℤ :=
  Matrix.of fun k i => Algebra.leftMulMatrix ω (g k.1 i.1) k.2 i.2

omit [Fintype ι] [DecidableEq n] in
theorem repr_coe {b : Basis n ℚ 𝔽} (hb : ∀ j, b j = ω j) (z : 𝓞 𝔽) (a : n) :
    b.repr (z : 𝔽) a = ω.repr z a := by
  have h : (z : 𝔽) = ∑ j, (ω.repr z j : ℚ) • b j := by
    conv_lhs => rw [← ω.sum_repr z]
    simp [hb, Int.cast_smul_eq_zsmul]
  rw [h, b.repr_sum_self]

omit [Fintype ι] in
theorem regular_toField {b : Basis n ℚ 𝔽} (hb : ∀ j, b j = ω j) (g : Matrix κ ι (𝓞 𝔽)) :
    regular b (toField g) = intCastMatrix₂ ℚ (regularInt ω g) := by
  funext k i
  simp only [regular, toField, intCastMatrix₂, regularInt, Matrix.of_apply, Matrix.map_apply]
  rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul, hb,
    show algebraMap (𝓞 𝔽) 𝔽 (g k.1 i.1) * ((ω i.2 : 𝓞 𝔽) : 𝔽) = ((g k.1 i.1 * ω i.2 : 𝓞 𝔽) : 𝔽) by simp,
    repr_coe ω hb]

omit [NumberField 𝔽] in
theorem mulVec_regularInt (g : Matrix κ ι (𝓞 𝔽)) (v : ι × n → ℤ) (k : κ) (a : n) :
    (regularInt ω g).mulVec v (k, a) = ω.repr (g.mulVec (fun i => ∑ c, v (i, c) • ω c) k) a := by
  have hv : ∀ i, ⇑(ω.repr (∑ c, v (i, c) • ω c)) = fun c => v (i, c) := fun i => ω.repr_sum_self _
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := congrFun (Algebra.leftMulMatrix_mulVec_repr ω (g k i) (∑ c, v (i, c) • ω c)) a
  rw [hv] at h
  rw [← h]
  simp [Matrix.mulVec, dotProduct, regularInt]

omit [NumberField 𝔽] in
theorem regularInt_injective {g : Matrix κ ι (𝓞 𝔽)} (hg : Function.Injective g.mulVec) :
    Function.Injective (regularInt ω g).mulVec := by
  intro v w h
  have hu : (fun i => ∑ c, v (i, c) • ω c) = fun i => ∑ c, w (i, c) • ω c := by
    apply hg
    funext k
    apply ω.repr.injective
    ext a
    rw [← mulVec_regularInt, ← mulVec_regularInt, h]
  funext ⟨i, c⟩
  have := congrArg (fun x => ω.repr x c) (congrFun hu i)
  simpa only [ω.repr_sum_self] using this
end Integral

section Bounds

theorem sumLogRowSupport_le {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) :
    sumLogRowSupport g ≤ Fintype.card κ * Real.log (1 + Fintype.card ι) := by
  classical
  unfold sumLogRowSupport
  calc _ ≤ ∑ _k : κ, Real.log (1 + Fintype.card ι) := Finset.sum_le_sum fun k _ =>
        Real.log_le_log (by positivity) (by gcongr; exact_mod_cast Finset.card_le_univ _)
    _ = _ := by simp

theorem zero_le_logHouse₃ {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] (x : 𝓞 𝔽) : 0 ≤ lh x :=
  Real.log_nonneg (le_max_left _ _)

theorem logRootDisc_nonneg' (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] : 0 ≤ logRootDisc 𝔽 := by
  have h : (1 : ℝ) ≤ |(discr 𝔽 : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero 𝔽)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (good : IsGoodBasis 𝔽 ω)
  {ι κ : Type} [Fintype ι] [Fintype κ]
include good

end Bounds

section Main
variable {A : Arith} (d : Degree A) {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  {B : ArithOver A 𝔽} (good : IsGoodBasis 𝔽 ω) (built : IsBuiltOn (ω := ω) B)

theorem finrank_pos' : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽))

end Main

end DegreeOverProof

end AbcNumberFields.DegreeFree
