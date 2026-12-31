import Functoriality.SmallRank.Algebra.Ultrapatching.Statement
import Mathlib
section

namespace Ultrapatching
open IsLocalRing Filter

variable (U : Ultrafilter ℕ)

def IsLim {A : Type*} [CommRing A] (I : Ideal A) (a : ℕ → A) (x : A) : Prop :=
  ∀ n, ∀ᶠ j in (U : Filter ℕ), x - a j ∈ I ^ n

theorem IsLim.unique {A : Type*} [CommRing A] {I : Ideal A} [IsHausdorff I A] {a : ℕ → A}
    {x y : A} (hx : IsLim U I a x) (hy : IsLim U I a y) : x = y := by
  rw [← sub_eq_zero]
  refine IsHausdorff.haus (I := I) inferInstance _ fun n => ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  obtain ⟨j, h2, h3⟩ := ((hx n).and (hy n)).exists
  simpa using sub_mem h2 h3

end Ultrapatching
end
section

namespace Ultrapatching
open MvPowerSeries IsLocalRing

variable {σ A : Type*} [CommRing A] [Finite σ]

noncomputable abbrev VariablesIdeal₅ (σ A : Type*) [CommRing A] : Ideal (MvPowerSeries σ A) :=
  Ideal.span (Set.range X)

omit [Finite σ] in
theorem monomial_mem_pow (m : σ →₀ ℕ) (a : A) :
    (monomial m a : MvPowerSeries σ A) ∈ VariablesIdeal₅ σ A ^ m.degree := by
  classical
  induction m using Finsupp.induction_linear generalizing a with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, pow_add, ← one_mul a, ← monomial_mul_monomial]
    exact Ideal.mul_mem_mul (hf 1) (hg a)
  | single i k =>
    have : (monomial (Finsupp.single i k) a : MvPowerSeries σ A) = C a * X i ^ k := by
      rw [X_pow_eq, ← monomial_zero_eq_C_apply, monomial_mul_monomial]; simp
    rw [this, Finsupp.degree_single]
    exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) k)

theorem mem_variablesIdeal_pow_of_coeff_eq_zero {n : ℕ} {f : MvPowerSeries σ A}
    (hf : ∀ d : σ →₀ ℕ, d.degree < n → coeff d f = 0) : f ∈ VariablesIdeal₅ σ A ^ n := by
  classical
  have hc : ∀ d : σ →₀ ℕ, ∃ c : σ →₀ ℕ, n ≤ d.degree → c ≤ d ∧ c.degree = n := by
    intro d
    by_cases h : n ≤ d.degree
    · obtain ⟨c, h1, h2⟩ := Finsupp.exists_le_degree_eq d n h
      exact ⟨c, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose c hc using hc
  have hfin : {m : σ →₀ ℕ | m.degree = n}.Finite :=
    (Finsupp.finite_of_degree_le n).subset fun m hm => le_of_eq hm
  let g : (σ →₀ ℕ) → MvPowerSeries σ A := fun m e =>
    if c (e + m) = m then coeff (e + m) f else 0
  have : f = ∑ m ∈ hfin.toFinset, monomial m 1 * g m := by
    ext d
    rw [map_sum]
    simp only [coeff_monomial_mul, one_mul]
    by_cases h : n ≤ d.degree
    · obtain ⟨h1, h2⟩ := hc d h
      rw [Finset.sum_eq_single (c d)]
      · rw [if_pos h1]
        change _ = if c (d - c d + c d) = c d then coeff (d - c d + c d) f else 0
        rw [tsub_add_cancel_of_le h1, if_pos rfl]
      · intro m _ hm
        split_ifs with h3
        · change (if c (d - m + m) = m then coeff (d - m + m) f else 0) = 0
          rw [tsub_add_cancel_of_le h3, if_neg (Ne.symm hm)]
        · rfl
      · intro h3; exact absurd (by simpa using h2) h3
    · rw [hf d (by omega)]
      refine (Finset.sum_eq_zero fun m hm => ?_).symm
      have hm' : m.degree = n := by simpa using hm
      rw [if_neg]
      intro h3
      exact h (hm' ▸ Finsupp.degree_mono h3)
  rw [this]
  refine Ideal.sum_mem _ fun m hm => Ideal.mul_mem_right _ _ ?_
  have hm' : m.degree = n := by simpa using hm
  exact hm' ▸ monomial_mem_pow m 1

theorem sub_trunc_mem (n : ℕ) (f : MvPowerSeries σ A) :
    f - (truncTotal n f : MvPolynomial σ A) ∈ VariablesIdeal₅ σ A ^ n :=
  mem_variablesIdeal_pow_of_coeff_eq_zero fun d hd => by
    rw [map_sub, MvPolynomial.coeff_coe, coeff_truncTotal _ hd, sub_self]

theorem ker_constantCoeff : RingHom.ker (constantCoeff (σ := σ) (R := A)) = VariablesIdeal₅ σ A := by
  apply le_antisymm
  · intro f hf
    rw [← pow_one (VariablesIdeal₅ σ A)]
    refine mem_variablesIdeal_pow_of_coeff_eq_zero fun d hd => ?_
    have : d = 0 := by
      rw [← Finsupp.degree_eq_zero_iff]; omega
    subst this; simpa using hf
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp

theorem ringHom_ext_of_hausdorff {B : Type*} [CommRing B] (J : Ideal B) [IsHausdorff J B]
    {f g : MvPowerSeries σ A →+* B} (hC : ∀ a, f (C a) = g (C a)) (hX : ∀ i, f (X i) = g (X i))
    (hJ : ∀ i, f (X i) ∈ J) : f = g := by
  have hp : ∀ p : MvPolynomial σ A, f p = g p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simpa using hC a
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp, hX]
  have key : ∀ h : MvPowerSeries σ A →+* B, (∀ i, h (X i) ∈ J) → ∀ n, ∀ x ∈ VariablesIdeal₅ σ A ^ n,
      h x ∈ J ^ n := by
    intro h hh n x hx
    have : (VariablesIdeal₅ σ A).map h ≤ J := by
      rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact hh i
    have h2 := Ideal.mem_map_of_mem h hx
    rw [Ideal.map_pow] at h2
    exact Ideal.pow_right_mono this n h2
  ext x
  rw [← sub_eq_zero]
  refine IsHausdorff.haus ‹IsHausdorff J B› _ fun n => ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  have h1 := key f hJ n _ (sub_trunc_mem n x)
  have h2 := key g (fun i => hX i ▸ hJ i) n _ (sub_trunc_mem n x)
  have := sub_mem h1 h2
  rwa [map_sub, map_sub, hp, sub_sub_sub_cancel_right] at this

theorem exists_lift {B : Type*} [CommRing B] (J : Ideal B) [IsAdicComplete J B]
    (c : A →+* B) (x : σ → B) (hx : ∀ i, x i ∈ J) :
    ∃ f : MvPowerSeries σ A →+* B, (∀ a, f (C a) = c a) ∧ ∀ i, f (X i) = x i := by
  have hk : ∀ n, ∀ p ∈ MvPolynomial.idealOfVars σ A ^ n,
      (Ideal.Quotient.mk (J ^ n)).comp (MvPolynomial.eval₂Hom c x) p = 0 := by
    intro n p hp
    have : (MvPolynomial.idealOfVars σ A).map (MvPolynomial.eval₂Hom c x) ≤ J := by
      rw [MvPolynomial.idealOfVars, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      simpa using hx i
    have h2 := Ideal.mem_map_of_mem (MvPolynomial.eval₂Hom c x) hp
    rw [Ideal.map_pow] at h2
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_right_mono this n h2)
  let F : ∀ n, MvPowerSeries σ A →+* B ⧸ J ^ n := fun n =>
    (Ideal.Quotient.lift _ _ (hk n)).comp (truncTotalAlgHom σ A n).toRingHom
  have hF : ∀ {m n : ℕ} (hle : m ≤ n), (Ideal.Quotient.factorPow J hle).comp (F n) = F m := by
    intro m n hle
    ext f
    have := hk m _ (truncTotal_sub_truncTotal_mem_pow_idealOfVars hle le_rfl f)
    rw [map_sub, sub_eq_zero] at this
    exact this
  have hP : ∀ p : MvPolynomial σ A,
      IsAdicComplete.liftRingHom J F hF p = MvPolynomial.eval₂Hom c x p := by
    intro p
    rw [← sub_eq_zero]
    refine IsHausdorff.haus (I := J) inferInstance _ fun n => ?_
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq,
      IsAdicComplete.mk_liftRingHom]
    have := (truncTotalAlgHom σ A n).commutes p
    change Ideal.Quotient.lift _ _ (hk n) (truncTotalAlgHom σ A n (algebraMap _ _ p)) = _
    rw [this]
    rfl
  refine ⟨IsAdicComplete.liftRingHom J F hF, fun a => ?_, fun i => ?_⟩
  · simpa using hP (MvPolynomial.C a)
  · simpa using hP (MvPolynomial.X i)

end Ultrapatching
end
section

namespace Ultrapatching
open MvPowerSeries IsLocalRing

variable {σ A : Type*} [CommRing A] [Finite σ]

theorem mem_pow_comap_iff (I : Ideal A) (n : ℕ) (f : MvPowerSeries σ A) :
    f ∈ (I.comap (constantCoeff (σ := σ))) ^ n ↔ ∀ d, coeff d f ∈ I ^ (n - d.degree) := by
  classical
  set N : Ideal (MvPowerSeries σ A) := I.comap (constantCoeff (σ := σ)) with hN
  have hXN : VariablesIdeal₅ σ A ≤ N := by
    rw [← ker_constantCoeff]; exact Ideal.ker_le_comap _
  constructor
  · intro hf
    induction n generalizing f with
    | zero => simp
    | succ n ih =>
      rw [pow_succ] at hf
      refine Submodule.mul_induction_on hf (fun a ha b hb d => ?_) (fun a b ha hb d => ?_)
      · rw [coeff_mul]
        refine Ideal.sum_mem _ fun p hp => ?_
        have hd : p.1.degree + p.2.degree = d.degree := by
          rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hp]
        by_cases h0 : p.2 = 0
        · have h2 : coeff p.2 b ∈ I := by rw [h0]; simpa [hN] using hb
          have h3 := Ideal.mul_mem_mul (ih a ha p.1) h2
          rw [← pow_succ] at h3
          exact Ideal.pow_le_pow_right (by omega) h3
        · have : p.2.degree ≠ 0 := fun h => h0 (Finsupp.degree_eq_zero_iff _ |>.1 h)
          exact Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right (by omega) (ih a ha p.1))
      · rw [map_add]; exact add_mem (ha d) (hb d)
  · intro hf
    have h1 := Ideal.pow_right_mono hXN n (sub_trunc_mem n f)
    suffices h : ((truncTotal n f : MvPolynomial σ A) : MvPowerSeries σ A) ∈ N ^ n by
      simpa using add_mem h1 h
    rw [(truncTotal n f).as_sum]
    change MvPolynomial.coeToMvPowerSeries.ringHom _ ∈ _
    rw [map_sum]
    refine Ideal.sum_mem _ fun d _ => ?_
    rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_monomial]
    by_cases hd : d.degree < n
    · rw [coeff_truncTotal _ hd]
      have e : (monomial d (coeff d f) : MvPowerSeries σ A) = C (coeff d f) * monomial d 1 := by
        rw [← monomial_zero_eq_C_apply, monomial_mul_monomial]; simp
      have hC : I.map (C (σ := σ)) ≤ N := by
        rw [Ideal.map_le_iff_le_comap]; intro a ha; simpa [hN] using ha
      have h2 := Ideal.mem_map_of_mem (C (σ := σ)) (hf d)
      rw [Ideal.map_pow] at h2
      have h3 := Ideal.mul_mem_mul (Ideal.pow_right_mono hC _ h2)
        (Ideal.pow_right_mono hXN _ (monomial_mem_pow d (1 : A)))
      rwa [← pow_add, Nat.sub_add_cancel hd.le, ← e] at h3
    · rw [coeff_truncTotal_eq_zero _ (by omega)]; simp

omit [Finite σ] in
theorem maximalIdeal_eq [IsLocalRing A] :
    maximalIdeal (MvPowerSeries σ A) = (maximalIdeal A).comap (constantCoeff (σ := σ)) := by
  ext f
  simp [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff]

theorem complete_ps [IsLocalRing A] [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A] :
    IsAdicComplete (maximalIdeal (MvPowerSeries σ A)) (MvPowerSeries σ A) where
  prec' f hf := by
    rw [maximalIdeal_eq] at hf ⊢
    have h1 : ∀ d : σ →₀ ℕ, ∃ L : A, ∀ n,
        coeff d (f (n + d.degree)) ≡ L [SMOD (maximalIdeal A ^ n • ⊤ : Submodule A A)] := by
      intro d
      refine IsPrecomplete.prec' _ fun {m n} hmn => ?_
      have := hf (show m + d.degree ≤ n + d.degree by omega)
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at this ⊢
      simpa using (mem_pow_comap_iff _ _ _).1 this d
    choose Lm hL using h1
    obtain ⟨F, hF⟩ : ∃ F : MvPowerSeries σ A, ∀ d, coeff d F = Lm d := ⟨Lm, fun _ => rfl⟩
    refine ⟨F, fun n => ?_⟩
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, mem_pow_comap_iff]
    intro d
    by_cases hd : d.degree ≤ n
    · have := hL d (n - d.degree)
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Nat.sub_add_cancel hd] at this
      rw [map_sub, hF]; exact this
    · rw [show n - d.degree = 0 by omega]; simp

omit [Finite σ] in
theorem finite_residue_ps [IsLocalRing A] [Finite (ResidueField A)] :
    Finite (ResidueField (MvPowerSeries σ A)) := by
  refine Finite.of_surjective (fun a : ResidueField A =>
    residue (MvPowerSeries σ A) (C (Quotient.out a))) fun y => ?_
  obtain ⟨f, rfl⟩ := residue_surjective y
  refine ⟨residue A (constantCoeff f), ?_⟩
  refine Ideal.Quotient.eq.2 ?_
  rw [maximalIdeal_eq, Ideal.mem_comap, map_sub, constantCoeff_C]
  exact Ideal.Quotient.eq.1 (Quotient.out_eq _)

omit [Finite σ] in
theorem ker_map_eq (P : Ideal A) (hP : P.FG) :
    RingHom.ker (MvPowerSeries.map (σ := σ) (Ideal.Quotient.mk P)) = P.map (C (σ := σ)) := by
  classical
  apply le_antisymm
  · obtain ⟨s, rfl⟩ := hP
    intro f hf
    have : ∀ d, ∃ c : s → A, ∑ i, c i • (i : A) = coeff d f := by
      intro d
      have h1 : coeff d f ∈ Ideal.span (s : Set A) := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, ← coeff_map, (RingHom.mem_ker).1 hf]; simp
      exact (Submodule.mem_span_finset' ..).1 h1
    choose c hc using this
    let g : s → MvPowerSeries σ A := fun i d => c d i
    have : f = ∑ i : s, g i * C (i : A) := by
      ext d
      rw [map_sum, ← hc d]
      simp only [coeff_mul_C, smul_eq_mul]
      rfl
    rw [this]
    exact Ideal.sum_mem _ fun i _ =>
      Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span i.2))
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem.2 ha]

theorem le_dim_ps : ringKrullDim A + Nat.card σ ≤ ringKrullDim (MvPowerSeries σ A) := by
  have h : ∀ n : ℕ, ringKrullDim A + n ≤ ringKrullDim (MvPowerSeries (Fin n) A) := by
    intro n
    induction n with
    | zero => simp [ringKrullDim_eq_of_ringEquiv (isEmptyEquiv (Fin 0) A).toRingEquiv]
    | succ n ih =>
      rw [ringKrullDim_eq_of_ringEquiv (MvPowerSeries.finSuccEquiv A n).toRingEquiv]
      refine le_trans ?_ ringKrullDim_succ_le_ringKrullDim_powerseries
      rw [Nat.cast_add, ← add_assoc, Nat.cast_one]
      gcongr
  rw [ringKrullDim_eq_of_ringEquiv (renameEquiv A (Finite.equivFin σ)).toRingEquiv]
  exact h _

end Ultrapatching
end
section

universe u
namespace Ultrapatching
open IsLocalRing

theorem dim_le_of_integral {S B : Type*} [CommRing S] [CommRing B] [Algebra S B]
    [Algebra.IsIntegral S B] (h : Function.Injective (algebraMap S B)) :
    ringKrullDim S ≤ ringKrullDim B := by
  have : FaithfulSMul S B := (faithfulSMul_iff_algebraMap_injective S B).2 h
  refine iSup_le fun l => ?_
  obtain ⟨P, hP, hlo⟩ := Ideal.nonempty_primesOver (S := B) l.head.asIdeal
  obtain ⟨L, hL, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
  rw [← hL]
  exact Order.LTSeries.length_le_krullDim L

variable {O Rloc RS M : Type u} [CommRing O] [CommRing Rloc] [CommRing RS] [AddCommGroup M]
  [Algebra O Rloc] [Algebra Rloc RS] [Module RS M] {b q g s : ℕ}

theorem Patched.finite (P : Patched O Rloc RS M b q g s) : Module.Finite (PatchedDeformationRing Rloc g) P.Minf := by
  refine Module.Finite.of_surjective (Fintype.linearCombination _ P.basis) fun m => ?_
  obtain ⟨c, hc⟩ := P.free.2 m
  exact ⟨fun i => P.ψ (c i), hc⟩

end Ultrapatching
end
section

universe u
namespace Ultrapatching
open IsLocalRing MvPowerSeries Matrix

theorem IsCNL.ps {A : Type u} [CommRing A] [IsLocalRing A] (h : IsCNL A) {σ : Type} [Finite σ] :
    IsCNL (MvPowerSeries σ A) :=
  have := h.noeth
  have := h.complete
  have := h.finite
  ⟨inferInstance, complete_ps, finite_residue_ps⟩

end Ultrapatching

end
