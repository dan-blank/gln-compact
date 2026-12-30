import AbcConjecture.NumberFields.Torelli.Theta.Siegel

noncomputable section
namespace AbcNumberFields.Torelli
open Complex Set Filter Metric Matrix
open scoped InnerProductSpace Topology ComplexConjugate Real

namespace Theta.PeriodFamilyThetas
variable {g : ℕ} {Ω : ComplexSquareMatrix₈ g}

theorem per_add (x y : Euc g) : per Ω (x + y) = per Ω x + per Ω y := by
  ext i; simp [per, mulVec, dotProduct, mul_add, Finset.sum_add_distrib]; ring

theorem per_sub (x y : Euc g) : per Ω (x - y) = per Ω x - per Ω y := by
  rw [eq_sub_iff_add_eq, ← per_add, sub_add_cancel]

theorem per_single (j : Fin g) : per Ω (EuclideanSpace.single j 1) = Pi.single j 1 := by
  ext i
  by_cases h : i = j <;> simp [per, mulVec, dotProduct, apply_ite im, h]

theorem per_inj (h : Upper Ω) : Function.Injective (per Ω) := by
  intro x y e
  rw [← sub_eq_zero, ← per_sub] at e
  rw [← sub_eq_zero]
  generalize x - y = u at e
  have h1 : (Ω.map im) *ᵥ (fun j => (u j).im) = 0 := by
    ext i
    simpa [per, mulVec, dotProduct] using congrArg im (congrFun e i)
  have h2 : (fun j => (u j).im) = 0 := by
    by_contra hh
    simpa [h1] using h.2.dotProduct_mulVec_pos hh
  have h3 := congrFun h2
  ext i
  simp only [Pi.zero_apply] at h3
  refine Complex.ext ?_ (h3 i)
  simpa [per, mulVec, dotProduct, h3] using congrArg re (congrFun e i)

theorem thetaChar_zero_even (Ω : ComplexSquareMatrix₈ g) (z : Fin g → ℂ) : thetaWithCharacteristic Ω 0 0 (-z) = thetaWithCharacteristic Ω 0 0 z := by
  unfold thetaWithCharacteristic
  rw [← (Equiv.neg (Fin g → ℤ)).tsum_eq]
  refine tsum_congr fun n => ?_
  simp [dotProduct, mulVec]

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] {F : Fam W B} {Λ : AddSubgroup W} {T : Euc g ≃L[ℝ] W}
  {Ω : B → ComplexSquareMatrix₈ g} {N : B → W →L[ℂ] (Fin g → ℂ)} {b : B}

theorem onto (hP : Periods F T Ω N) (hb : b ∈ F.D) (w : W) : ∃ x, F.z b (T x) = w := by
  have : Function.Injective (F.z b).toLinearMap := by
    intro x y e
    obtain ⟨x, rfl⟩ := T.surjective x
    obtain ⟨y, rfl⟩ := T.surjective y
    refine congrArg T (per_inj (hP.upper b hb) ?_)
    rw [← hP.eq b hb, ← hP.eq b hb]
    exact congrArg _ e
  obtain ⟨y, rfl⟩ := LinearMap.injective_iff_surjective.1 this w
  exact ⟨T.symm y, by simp⟩

theorem N_inj (hP : Periods F T Ω N) (hb : b ∈ F.D) : Function.Injective (N b) := by
  intro x y e
  obtain ⟨x, rfl⟩ := onto hP hb x
  obtain ⟨y, rfl⟩ := onto hP hb y
  rw [hP.eq b hb, hP.eq b hb] at e
  rw [per_inj (hP.upper b hb) e]

omit [FiniteDimensional ℂ W] in
theorem N_sum (hP : Periods F T Ω N) (hb : b ∈ F.D) (v : Fin g → ℂ) :
    N b (∑ j, v j • F.z b (T (EuclideanSpace.single j 1))) = v := by
  simp only [map_sum, map_smul, hP.eq b hb, per_single]
  exact (pi_eq_sum_univ' v).symm

variable (F T N) in
def Q (p : B × W) : ℂ := -∑ j, N p.1 p.2 j * F.ℓ (T (EuclideanSpace.single j 1)) p.2

theorem Q_eq (hT : Std Λ T) (hP : Periods F T Ω N) (hb : b ∈ F.D) (x : Euc g) :
    F.ℓ (T x) (F.z b (T x)) + Q F T N (b, F.z b (T x)) = π * I * ((fun j => ((x j).im : ℂ)) ⬝ᵥ per (Ω b) x) := by
  have e := N_inj hP hb (N_sum hP hb (N b (F.z b (T x))))
  have e' := congrArg (F.ℓ (T x)) e
  simp only [map_sum, map_smul, smul_eq_mul] at e'
  rw [← e', Q, ← sub_eq_add_neg, ← Finset.sum_sub_distrib, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_sub, F.gauge b hb, hT.1, hP.eq b hb, sy, EuclideanSpace.inner_single_right]
  simp; ring

omit [FiniteDimensional ℂ W] in
theorem analyticAt_N_of_periods (hP : Periods F T Ω N) {p : B × W} (hb : p.1 ∈ F.D) : AnalyticAt ℂ (fun q : B × W => N q.1 q.2) p :=
  ((ContinuousLinearMap.id ℂ (W →L[ℂ] (Fin g → ℂ))).analyticAt_bilinear _).comp₂ ((hP.anN _ hb).comp analyticAt_fst)
    analyticAt_snd

omit [FiniteDimensional ℂ W] in
theorem analyticAt_Q_of_periods (hP : Periods F T Ω N) {p : B × W} (hb : p.1 ∈ F.D) : AnalyticAt ℂ (Q F T N) p :=
  (Finset.analyticAt_fun_sum _ fun j _ => (analyticAt_pi_iff.1 (analyticAt_N_of_periods hP hb) j).mul
    (((F.ℓ _).analyticAt _).comp analyticAt_snd)).neg

omit [FiniteDimensional ℂ W] in
theorem analyticAt_family_theta (hA : ThetaSeriesAnalytic) (hP : Periods F T Ω N) {p : B × W} (hb : p.1 ∈ F.D) (u v : Fin g → ℂ) (r : ℂ) :
    AnalyticAt ℂ (fun q : B × W => thetaWithCharacteristic (Ω q.1) u v (r • N q.1 q.2)) p :=
  (hA g u v (fun i j => Ω p.1 i j) _ (hP.upper _ hb)).comp₂ (f := fun q : B × W => fun i j => Ω q.1 i j)
    (AnalyticAt.pi fun i => AnalyticAt.pi fun j => (hP.an i j _ hb).comp analyticAt_fst)
    ((analyticAt_N_of_periods hP hb).fun_const_smul (c := r))

omit [FiniteDimensional ℂ W] in
theorem sec (hT : Std Λ T) {n : ℕ} {χ s : Euc g → ℂ} {s' : W → ℂ} (h : Sec (gauss g) n χ s) (e : ∀ x, s' (T x) = s x) :
    Sec Λ n (fun l => χ (T.symm l)) s' := by
  intro l hl
  obtain ⟨l, rfl⟩ := T.surjective l
  have := h l ((hT.2 l).1 hl)
  refine ⟨by simpa using this.1, fun x => ?_⟩
  obtain ⟨x, rfl⟩ := T.surjective x
  rw [← map_add, e, e, this.2, hT.1]; simp

end Theta.PeriodFamilyThetas
open Theta.PeriodFamilyThetas

end AbcNumberFields.Torelli
