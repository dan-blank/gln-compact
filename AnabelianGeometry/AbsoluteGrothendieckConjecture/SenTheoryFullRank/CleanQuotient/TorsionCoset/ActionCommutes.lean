import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.TorsionCoset.Character
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Jets.TaylorCoefficientAction
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Jets.TorsionPointJets
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Jets.TaylorIdentity

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly AbsoluteGrothendieck.PolydiscTaylorSeries.Gd AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd MvPowerSeries Filter Topology

noncomputable section

section Fix

variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem smul_rootOfUnity_eq_of_isOneModPow₂ {n : ℕ} {ze : Fin h → ℂ_[p]} (hze : ∀ i, ze i ^ (p ^ n) = 1) (σ : padicInertiaSubgroup p)
    (hσ : isOneModPow p n (inertiaCyclotomicCharVal p σ)) (i : Fin h) : σ • ze i = ze i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : ze i = 1 := by simpa using hze i
    rw [this]
    exact map_one (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ)
  · have h1 := a_fix_z (z := fun i => ze i - 1) hn (one_add_sub_one_pow_prime_pow_eq_one hze) σ hσ i
    have h2 : (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) (ze i - 1) = ze i - 1 := h1
    rw [map_sub, map_one] at h2
    exact sub_left_injective h2

end Fix

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {d' e' : ℕ} {act' : padicInertiaSubgroup p →* (padicRationalSpace p (d' + 1 + e') ≃ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e'))}
    {c' : Fin (d' + 1) → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])} {up' : Fin e' → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])}
    {S : W4Base p Cp G} {L : LeafData S} {h : ℕ}

section LeafAct

variable (Y : leafFunctionData S L)

theorem act_X_const (σ : G) (i : Fin S.g) : constantCoeff (Y.act σ (X i)) = 0 := by
  show constantCoeff (Y.act σ ((⟨X i, AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.act_X_int i⟩ : S.integralPowerSeries) : S.PS)) = 0
  rw [Y.act_int]
  exact L.actR_X σ _ (constantCoeff_X i)

theorem leaf_act_add (σ : G) (F F' : S.PS) : Y.act σ (F + F') = Y.act σ F + Y.act σ F' := by
  rw [AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.act_eq_subst Y σ (F + F'), AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.act_eq_subst Y σ F,
    AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.act_eq_subst Y σ F', map_add, subst_add (AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.act_hsX Y σ)]

theorem leaf_act_mul (σ : G) (F F' : S.PS) : Y.act σ (F * F') = Y.act σ F * Y.act σ F' := by
  rw [AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.act_eq_subst Y σ (F * F'), AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.act_eq_subst Y σ F,
    AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.act_eq_subst Y σ F', map_mul, subst_mul (AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.act_hsX Y σ)]

theorem leaf_act_C (σ : G) (c : Cp) : Y.act σ (C c) = C (σ • c) := by
  rw [AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.act_eq_subst Y σ, MvPowerSeries.map_C, subst_C]
  rfl

theorem constantCoeff_leaf_act (σ : G) (F : S.PS) : constantCoeff (Y.act σ F) = σ • constantCoeff F := by
  rw [AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.act_eq_subst Y σ, constantCoeff_subst_of_constantCoeff_eq_zero₂ (AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.act_hsX Y σ)
    (act_X_const Y σ), constantCoeff_map]
  rfl

end LeafAct

variable (O : baseLyingOverHodgeTateDatum d' e' act' c' up' S) (Y : leafFunctionData S L)
  {q : padicRationalSpace p h →ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e')} {ze : Fin h → ℂ_[p]}

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset
