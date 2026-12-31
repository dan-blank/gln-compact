import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.TorsionCoset.TaylorSeries

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J MvPowerSeries Filter Topology

noncomputable section

section Root

variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem norm_eq_one_of_pow_prime_pow_eq_one {m : ℕ} {ze : Fin h → ℂ_[p]} (hze : ∀ i, ze i ^ (p ^ m) = 1) (i : Fin h) :
    ‖ze i‖ = 1 := by
  have h1 : ‖ze i‖ ^ (p ^ m) = 1 := by rw [← norm_pow, hze i, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _)
    (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)).1 h1

theorem one_add_sub_one_pow_prime_pow_eq_one {m : ℕ} {ze : Fin h → ℂ_[p]} (hze : ∀ i, ze i ^ (p ^ m) = 1) :
    ∀ i, (1 + (ze i - 1)) ^ (p ^ m) = 1 := fun i => by rw [add_sub_cancel, hze i]

theorem norm_sub_one_lt_one_of_pow_prime_pow_eq_one {m : ℕ} {ze : Fin h → ℂ_[p]} (hze : ∀ i, ze i ^ (p ^ m) = 1) (i : Fin h) :
    ‖ze i - 1‖ < 1 :=
  AbsoluteGrothendieck.PolydiscTaylorSeries.Gd.sub_root_norm m (fun i => ze i - 1) (one_add_sub_one_pow_prime_pow_eq_one hze) i

theorem norm_sub_one_le_one_of_pow_prime_pow_eq_one {m : ℕ} {ze : Fin h → ℂ_[p]} (hze : ∀ i, ze i ^ (p ^ m) = 1) (i : Fin h) :
    ‖ze i - 1‖ ≤ 1 := (norm_sub_one_lt_one_of_pow_prime_pow_eq_one hze i).le

theorem rad_exists {m : ℕ} {ze : Fin h → ℂ_[p]} (hze : ∀ i, ze i ^ (p ^ m) = 1) {x : ℝ}
    (hx : x < 1) : ∃ k : ℕ, x ≤ torsionPointRadius p k ∧ ∀ i, ‖ze i - 1‖ ≤ torsionPointRadius p k := by
  classical
  by_cases hh : h = 0
  · subst hh
    obtain ⟨k, hk⟩ := exists_le_rho_of_lt_one (p := p) hx
    exact ⟨k, hk, fun i => i.elim0⟩
  · have hne : (Finset.univ : Finset (Fin h)).Nonempty := ⟨⟨0, Nat.pos_of_ne_zero hh⟩, Finset.mem_univ _⟩
    have hlt : Finset.univ.sup' hne (fun i => ‖ze i - 1‖) < 1 :=
      (Finset.sup'_lt_iff hne).2 fun i _ => norm_sub_one_lt_one_of_pow_prime_pow_eq_one hze i
    obtain ⟨k, hk⟩ := exists_le_rho_of_lt_one (p := p) (max_lt hx hlt)
    refine ⟨k, (le_max_left _ _).trans hk, fun i => ?_⟩
    exact (Finset.le_sup' (fun i => ‖ze i - 1‖) (Finset.mem_univ i)).trans
      ((le_max_right _ _).trans hk)

end Root

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {d' e' : ℕ} {act' : padicInertiaSubgroup p →* (padicRationalSpace p (d' + 1 + e') ≃ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e'))}
    {c' : Fin (d' + 1) → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])} {up' : Fin e' → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])}
    {S : W4Base p Cp G} {L : LeafData S} {h : ℕ}

def preservesLattice (q : padicRationalSpace p h →ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e')) : Prop :=
  ∀ a : padicRationalSpace p h, (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖q a i‖ ≤ 1

theorem single_norm (i k : Fin h) : ‖(Pi.single i (1 : ℚ_[p]) : padicRationalSpace p h) k‖ ≤ 1 := by
  rw [Pi.single_apply]
  split_ifs <;> simp

variable (O : baseLyingOverHodgeTateDatum d' e' act' c' up' S) (Y : leafFunctionData S L)
  (q : padicRationalSpace p h →ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e')) (ze : Fin h → ℂ_[p])

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset
