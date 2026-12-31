import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.TorsionCoset.Pullback
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.LeafPullback.Equivariance

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly AbsoluteGrothendieck.PolydiscTaylorSeries.Gd MvPowerSeries Filter Topology

noncomputable section

section Gen

variable {p : ℕ} [Fact p.Prime] {h : ℕ}

def padicIntLattice (p h : ℕ) [Fact p.Prime] : AddSubgroup (padicRationalSpace p h) where
  carrier := {a | ∀ i, ‖a i‖ ≤ 1}
  zero_mem' := by intro i; simp
  add_mem' := by
    intro a b ha hb i
    exact (IsUltrametricDist.norm_add_le_max (a i) (b i)).trans (max_le (ha i) (hb i))
  neg_mem' := by intro a ha i; simpa using ha i

theorem padicIntLattice_single (i : Fin h) : (Pi.single i 1 : padicRationalSpace p h) ∈ padicIntLattice p h :=
  single_norm i

def padicIntBinomialProduct (a : padicRationalSpace p h) : padicIntMvPowerSeries p h := ∏ j, onePlusXPadicPow p j (latticeCoord a j)

theorem padicIntBinomialProduct_add {a b : padicRationalSpace p h} (ha : a ∈ padicIntLattice p h) (hb : b ∈ padicIntLattice p h) :
    padicIntBinomialProduct (a + b) = padicIntBinomialProduct a * padicIntBinomialProduct b := by
  unfold padicIntBinomialProduct
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [latticeCoord_add₂ ha hb, padicBinomialPow_add]

theorem padicIntBinomialProduct_zero : padicIntBinomialProduct (0 : padicRationalSpace p h) = 1 := by
  unfold padicIntBinomialProduct
  simp only [latticeCoord_zero, padicBinomialPow_zero, Finset.prod_const_one]

theorem padicIntBinomialProduct_single (i : Fin h) : padicIntBinomialProduct (Pi.single i 1 : padicRationalSpace p h) = onePlusXPadicPow p i 1 := by
  unfold padicIntBinomialProduct
  rw [Finset.prod_eq_single i]
  · rw [latticeCoord_single, if_pos rfl]
  · intro j _ hji
    rw [latticeCoord_single, if_neg hji, padicBinomialPow_zero]
  · intro hi; exact absurd (Finset.mem_univ _) hi

end Gen

section ConstSub

variable {K : Type*} [CommRing K] {h g : ℕ}

theorem constantCoeff_subst_of_constantCoeff_eq_zero₂ {a : Fin h → MvPowerSeries (Fin g) K} (ha : HasSubst a)
    (ha0 : ∀ i, constantCoeff (a i) = 0) (F : MvPowerSeries (Fin h) K) :
    constantCoeff (subst a F) = constantCoeff F := by
  have e : F = (F - C (constantCoeff F)) + C (constantCoeff F) := by ring
  have h0 : constantCoeff (F - C (constantCoeff F)) = 0 := by
    rw [map_sub, constantCoeff_C, sub_self]
  conv_lhs => rw [e]
  rw [subst_add ha, subst_C, map_add, constantCoeff_subst_eq_zero ha ha0 h0, constantCoeff_C,
    zero_add]

end ConstSub

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {d' e' : ℕ} {act' : padicInertiaSubgroup p →* (padicRationalSpace p (d' + 1 + e') ≃ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e'))}
    {c' : Fin (d' + 1) → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])} {up' : Fin e' → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])}
    {S : W4Base p Cp G} {L : LeafData S} {h : ℕ}
    (O : baseLyingOverHodgeTateDatum d' e' act' c' up' S) (Y : leafFunctionData S L)
    {q : padicRationalSpace p h →ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e')} {ze : Fin h → ℂ_[p]} {m : ℕ}

def quotientLatticeImage (q : padicRationalSpace p h →ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e')) (a : padicRationalSpace p h) : padicRationalSpace p S.h :=
  q a ∘ Fin.cast O.hh

def evalAtTorsion (hze : ∀ i, ze i ^ (p ^ m) = 1) : padicIntMvPowerSeries p h →+* ℂ_[p] :=
  polydiscEvalRingHom (fun i => ze i - 1) (norm_sub_one_lt_one_of_pow_prime_pow_eq_one hze)

theorem evalAtTorsion_apply (hze : ∀ i, ze i ^ (p ^ m) = 1) (f : padicIntMvPowerSeries p h) :
    evalAtTorsion hze f = taylorCoeffAt (fun i => ze i - 1) (MvPowerSeries.map (rankOneBaseCp p).ι f) 0 := by
  rw [evalAtTorsion, polydiscEvalRingHom_apply, taylorSeries_apply_eq_taylorCoeffAt]

theorem evalAtTorsion_single (hze : ∀ i, ze i ^ (p ^ m) = 1) (i : Fin h) :
    evalAtTorsion hze (padicIntBinomialProduct (Pi.single i 1 : padicRationalSpace p h)) = ze i := by
  rw [padicIntBinomialProduct_single, evalAtTorsion, polydiscEvalRingHom_apply, eval_binomialSeries_one, add_sub_cancel]

theorem evalAtTorsion_norm (hze : ∀ i, ze i ^ (p ^ m) = 1) (f : padicIntMvPowerSeries p h) : ‖evalAtTorsion hze f‖ ≤ 1 := by
  rw [evalAtTorsion_apply, ← taylorSeriesAt_coeff, coeff_zero_eq_constantCoeff_apply]
  rw [← coeff_zero_eq_constantCoeff_apply]
  exact norm_coeff_taylorSeriesAt_le_one (norm_sub_one_le_one_of_pow_prime_pow_eq_one hze) (polydisc_tay_int f) 0

theorem exists_radius_norm_rootOfUnity_sub_one_le (hze : ∀ i, ze i ^ (p ^ m) = 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ i, ‖ze i - 1‖ ≤ r := by
  obtain ⟨k, -, hk⟩ := rad_exists hze (x := 0) zero_lt_one
  obtain ⟨h0, h1⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii (rho_mem_admissibleNormRadii₂ (p := p) k)
  exact ⟨_, h0, h1, hk⟩

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset
