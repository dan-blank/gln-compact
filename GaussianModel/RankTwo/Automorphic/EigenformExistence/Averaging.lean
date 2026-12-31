import GaussianModel.RankTwo.Automorphic.Measure.Iwasawa

noncomputable section
namespace Automorphic.Existence
open NumberField MeasureTheory Topology GaussianFoundations.Ideles RankTwoForms.Statement
open Matrix.GeneralLinearGroup (map)
open scoped BoundedContinuousFunction

theorem exists_equivariant {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    (L H : Subgroup G) [IsClosed (L : Set G)] [CompactSpace H] {χ : G → Circle} (c : Continuous χ) (mul : ∀ k ∈ H, ∀ l ∈ H, χ (k * l) = χ k * χ l)
    (one : ∀ k ∈ H, k ∈ L → χ k = 1) : ∃ φ : G →ᵇ ℂ, φ 1 ≠ 0 ∧ (∀ l ∈ L, ∀ g, φ (l * g) = φ g) ∧ ∀ k ∈ H, ∀ g, χ k * φ (g * k) = φ g := by
  have c : Continuous fun k : H => (χ k : ℂ) := by fun_prop
  obtain ⟨u, a, b, l⟩ := exists_continuous_zero_one_of_isCompact ((isClosed_le (Complex.continuous_re.comp c) (continuous_const (y := 0))).isCompact.image
    (f := fun k : H => ((k.1⁻¹ : G) : G ⧸ L)) (QuotientGroup.continuous_mk.comp (by fun_prop))) (isClosed_singleton (x := ((1 : G) : G ⧸ L)))
    (Set.disjoint_singleton_right.2 fun ⟨k, l, e⟩ => by norm_num [one k k.2 (by simpa using QuotientGroup.eq.1 e)] at l)
  obtain ⟨Φ, d, e⟩ : ∃ Φ : G → ℝ, Continuous Φ ∧ ∀ g, Φ g = u (g⁻¹ : G) := ⟨_, u.2.comp (QuotientGroup.continuous_mk.comp continuous_inv), fun _ => rfl⟩
  let := borel H
  have : BorelSpace H := ⟨rfl⟩
  have t : Continuous fun p : G × H => χ p.2 * (Φ (p.1 * p.2) : ℂ) := c.snd'.mul (by fun_prop)
  refine ⟨.ofNormedAddCommGroup (fun g => ∫ k : H, χ k * (Φ (g * k) : ℂ) ∂.haar)
    (continuousOn_univ.1 (continuousOn_integral_of_compact_support isCompact_univ t.continuousOn (by simp))) _
    fun g => norm_integral_le_of_norm_le_const (C := 1) (.of_forall fun k => by simpa [e, abs_of_nonneg (l _).1] using (l _).2), ?_⟩
  simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup]
  refine ⟨Complex.ne_zero_of_re_pos ?_, fun x m g => congrArg _ (funext fun k => ?_), fun x m g => ?_⟩
  · have t := t.comp (.prodMk_right 1)
    refine lt_of_lt_of_eq ?_ (integral_re (t.integrable_of_hasCompactSupport (.of_compactSpace _)))
    refine (RCLike.continuous_re.comp t).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) (.of_compactSpace _) (fun k => ?_)
      (by simp [e, b rfl, one 1 H.one_mem L.one_mem])
    obtain p | p := le_total (χ k : ℂ).re 0
    · simp [e, a ⟨k, p, rfl⟩]
    · simpa [e] using mul_nonneg p (l _).1
  · rw [e, e, mul_assoc, mul_inv_rev x, QuotientGroup.mk_mul_of_mem _ (inv_mem m)]
  · rw [← integral_const_mul, eq_comm, ← integral_mul_left_eq_self _ ⟨x, m⟩]
    simp [mul x m, mul_assoc]

variable {F : Type} [Field F] [NumberField F]

end Automorphic.Existence
