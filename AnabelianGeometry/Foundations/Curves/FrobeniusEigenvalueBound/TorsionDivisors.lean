import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
/-! Bridge, divisor half: if `P` kills the `N`-torsion of `Pic` under `s`, then `P` in `s` makes every `f` with divisor in `N Div` an `N`-th power. -/
noncomputable section
open PadicSections.B Polynomial
namespace PadicSections.G.FrobeniusEigenvalueBound
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem isDivOf_zpow {f : F} {D : HDiv k F} (h : IsDivOf k F f D) (n : ℤ) : IsDivOf k F (f ^ n) (n • D) := fun V t ht => by
  rw [map_zpow₀, h V t ht, ← zpow_mul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

theorem isDivOf_prod (f : ℕ → F) (D : ℕ → HDiv k F) (h : ∀ i, IsDivOf k F (f i) (D i)) (n : ℕ) :
    IsDivOf k F (∏ i ∈ Finset.range n, f i) (∑ i ∈ Finset.range n, D i) := fun V t ht => by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.prod_range_succ, Finset.sum_range_succ, map_mul, ih, h n V t ht, Finsupp.add_apply, zpow_add₀ (Voc_unif_ne_zero V ht)]

/-- `push` is `isDivOf_push`, `const` the fact that a function without zeros and poles is constant: both are in gln. -/
theorem prod_eq_pow_of_kills_torsion [IsAlgClosed k] (s : ConstantPreservingAut₃ k F)
    (push : ∀ (f : F) (D : HDiv k F), IsDivOf k F f D → IsDivOf k F (s.σ f) (HDiv.push s D))
    (const : ∀ h : F, h ≠ 0 → IsDivOf k F h 0 → h ∈ Set.range (algebraMap k F)) (P : ℤ[X]) (N : ℕ) (hN : 0 < N)
    (hP : ∀ x : Pic k F, N • x = 0 → aeval ((Pic.push s).toIntLinearMap : Module.End ℤ (Pic k F)) P x = 0)
    (f : F) (f0 : f ≠ 0) (D : HDiv k F) (hD : IsDivOf k F f ((N : ℤ) • D)) :
    ∃ g : F, ∏ i ∈ Finset.range (P.natDegree + 1), (⇑s.σ)^[i] f ^ P.coeff i = g ^ N := by
  have hx : N • (QuotientAddGroup.mk D : Pic k F) = 0 :=
    (QuotientAddGroup.eq_zero_iff (N := Prin k F) (N • D)).2 ⟨f, f0, by rwa [natCast_zsmul] at hD⟩
  have it : ∀ i : ℕ, ((Pic.push s).toIntLinearMap ^ i : Module.End ℤ (Pic k F)) (QuotientAddGroup.mk D) = QuotientAddGroup.mk ((HDiv.push s)^[i] D) := fun i => by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', Module.End.mul_apply, ih, Function.iterate_succ_apply']; rfl
  have hE := hP _ hx
  rw [aeval_eq_sum_range, LinearMap.sum_apply] at hE
  simp only [LinearMap.smul_apply, it] at hE
  have hE' : (∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i • (HDiv.push s)^[i] D) ∈ Prin k F := by
    rw [← QuotientAddGroup.eq_zero_iff, ← hE]; exact map_sum (QuotientAddGroup.mk' (Prin k F)) _ _
  obtain ⟨g, g0, hg⟩ := hE'
  have pi : ∀ i : ℕ, IsDivOf k F ((⇑s.σ)^[i] f) ((N : ℤ) • (HDiv.push s)^[i] D) := fun i => by
    induction i with
    | zero => exact hD
    | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← map_zsmul]; exact push _ _ ih
  have hA := isDivOf_prod _ _ (fun i => isDivOf_zpow (pi i) (P.coeff i)) (P.natDegree + 1)
  set A := ∏ i ∈ Finset.range (P.natDegree + 1), (⇑s.σ)^[i] f ^ P.coeff i
  have A0 : A ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ fun h => f0 (s.σ.injective.iterate i (h.trans (iterate_map_zero s.σ i).symm))
  obtain ⟨c, hc⟩ := const (A / g ^ N) (div_ne_zero A0 (pow_ne_zero _ g0)) fun V t ht => by
    have hB := isDivOf_zpow hg (N : ℤ) V t ht
    rw [Finset.smul_sum, zpow_natCast] at hB
    rw [map_div₀, hA V t ht, hB, Finset.sum_congr rfl fun i _ => smul_comm (P.coeff i) (N : ℤ) _, div_self (zpow_ne_zero _ (Voc_unif_ne_zero V ht))]; simp
  obtain ⟨d, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hN
  exact ⟨algebraMap k F d * g, by rw [mul_pow, ← map_pow, hc, div_mul_cancel₀ _ (pow_ne_zero _ g0)]⟩
end PadicSections.G.FrobeniusEigenvalueBound
