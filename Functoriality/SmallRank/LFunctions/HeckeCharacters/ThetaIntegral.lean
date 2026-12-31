import Functoriality.SmallRank.LFunctions.Hecke.GaussianTheta
section
open MeasureTheory Set Complex NumberField NumberField.InfinitePlace NumberField.mixedEmbedding WeilDeligneTheory.F
open scoped Real Classical Pointwise
noncomputable section
namespace LocalCoefficients.GlobalHeckeLFunctions
open ClassFieldsTheory ClassFieldsTheory.Th
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
variable {K : Type} [Field K] [NumberField K]
open NumberField.Units NumberField.Units.dirichletUnitTheorem Filter Asymptotics
variable {Φ : K → ℂ} {V : Subgroup Kˣ} {β : logSpace K → ℝ} {t : RealInfinitePlace₂ K → ℝ}
def Str (f : ℂ → ℂ) : Prop := ∀ a b : ℝ, ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖f s‖ ≤ C
lemma Str.const (c : ℂ) : Str fun _ => c := fun _ _ => ⟨‖c‖, fun _ _ _ => le_rfl⟩
lemma Str.mul {f g} (hf : Str f) (hg : Str g) : Str fun s => f s * g s := fun a b => by
  obtain ⟨C, h⟩ := hf a b; obtain ⟨D, k⟩ := hg a b
  refine ⟨C * D, fun s x y => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (h s x y) (k s x y) (norm_nonneg _) ((norm_nonneg _).trans (h s x y))
lemma Str.exp (r : ℝ) : Str fun s => cexp (r * s) := fun a b => ⟨Real.exp (|r| * (|a| + |b|)), fun s x y => by
  rw [norm_exp, re_ofReal_mul, Real.exp_le_exp]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]; gcongr
  exact abs_le.2 ⟨by linarith [neg_abs_le a, abs_nonneg b], by linarith [le_abs_self b, abs_nonneg a]⟩⟩
lemma FT_unit_mul_mul_inv_eq {N : ℕ} (h : Lev N Φ) {a b : ℂ} (s : a * b = 1) (ε : (𝓞 K)ˣ) (hε : ∀ x, Φ (ε * x) * a = Φ x) (y : K) :
    FT N Φ (ε * y) * b = FT N Φ y := by
  have := finite_integersModSquare₂ (K := K) h.1
  have := Fintype.ofFinite (IntegersModSquare₂ K N)
  have c : (∀ a : 𝓞 K, eT (N * a * (ε * y)) = 1) ↔ ∀ a : 𝓞 K, eT (N * a * y) = 1 := by
    refine ⟨fun H a => ?_, fun H a => ?_⟩
    · have := H (a * (ε⁻¹ : (𝓞 K)ˣ))
      have e : (((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * ε = 1 := by
        rw [RingOfIntegers.coe_eq_algebraMap, ← map_mul]; simp
      rw [← this]; congr 1; push_cast
      linear_combination -(N * a * y) * e
    · rw [← H (a * ε)]; congr 1; push_cast; ring
  unfold FT
  rw [c]
  split_ifs with H
  · rw [mul_assoc]; congr 1
    simp only [finsum_eq_sum_of_fintype]
    rw [← Equiv.sum_comp (Units.map (Ideal.Quotient.mk (Ideal.span {(N : 𝓞 K) ^ 2})).toMonoidHom ε).mulLeft
      fun j : IntegersModSquare₂ K N => Φ (((Quotient.out j : 𝓞 K) : K) / N) * (eT (((Quotient.out j : 𝓞 K) : K) / N * y) : ℂ),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨c, hc⟩ := red h.1 ((ε : 𝓞 K) * Quotient.out j)
    rw [map_mul, Ideal.Quotient.mk_out] at hc
    erw [hc]
    rw [h.2.2, add_mul, AddChar.map_add_eq_mul, H, mul_one, ← hε]
    have e1 : (((ε : 𝓞 K) * Quotient.out j : 𝓞 K) : K) / N = ε * (((Quotient.out j : 𝓞 K) : K) / N) := by
      push_cast; ring
    rw [e1, show ((Quotient.out j : 𝓞 K) : K) / N * (ε * y) = ε * (((Quotient.out j : 𝓞 K) : K) / N) * y by ring]
    rw [mul_right_comm, mul_assoc (Φ _), s, mul_one]
  · simp
lemma wt_ind : Wt (IntegerUnitsSubgroup K) ind := by
  obtain ⟨R, hR⟩ := (show Bornology.IsBounded (UnitLatticeFundamentalDomain K) from ZSpan.fundamentalDomain_isBounded _).exists_norm_le
  refine ⟨measurable_one.indicator (ZSpan.fundamentalDomain_measurableSet _), ⟨1, fun h => ?_⟩,
    ⟨R, fun h hh => hR _ (mem_of_indicator_ne_zero hh)⟩, hasSum_units_indicator⟩
  unfold ind; by_cases H : h ∈ UnitLatticeFundamentalDomain K <;> simp [H]
end LocalCoefficients.GlobalHeckeLFunctions
end
end
