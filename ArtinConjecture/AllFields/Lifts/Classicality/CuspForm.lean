import ArtinConjecture.AllFieldsProofs.Statements.MainTheorem.Defs
import ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.WeightsAndLevels
import ArtinConjecture.AllFields.Assembly.Induction.FlagsLatticesDefs
import ArtinConjecture.AllFieldsProofs.GaloisRepresentations.BalancedRepresentations.Main
import ArtinConjecture.AllFieldsProofs.GaloisRepresentations.BalancedRepresentations.DeterminantPower
import ArtinConjecture.AllFieldsProofs.GaloisRepresentations.BalancedRepresentations.RelativeChebotarevEigenvalues
import ArtinConjecture.AllFieldsProofs.GaloisRepresentations.BalancedRepresentations.PureCharacterWeight
import Functoriality.Statements.AutomorphicForms.ModelComparison.Archimedean
import Functoriality.Statements.AutomorphicForms.IsobaricSums.Defs
import ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.ParameterInduction
import Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.StandardParabolics
import ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.HighestWeight
import ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.SphericalAction
import Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.PointIdeals
import ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.EigenclassExistence
import ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.IsobaricParameters
import ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.TopCase
import ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.InductiveStep
import ArtinConjecture.GaloisFields.RealGroups.LocalParameters.ArchimedeanPlace
import ArtinConjecture.GaloisFields.AutomorphicForms.ParabolicCohomology.Main
import ArtinConjecture.GaloisFields.AutomorphicForms.Cuspidality.TotallyComplexField
import ArtinConjecture.GaloisFields.AutomorphicForms.LatticeDatum.TotallyComplexExistence
import ArtinConjecture.GaloisFields.AutomorphicForms.ModerateGrowth.Main
import ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicModule.VectorExistence
import ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicModule.Wigner
import ArtinConjecture.GaloisFields.AutomorphicForms.HarmonicModule.Weight
import ArtinConjecture.GaloisFields.Assembly.ZetaTower.Step
import ArtinConjecture.GaloisFields.HeckeAlgebras.Spherical.Existence
import ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.RegularAlgebraicForm
import ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.CuspidalNotSum
import Reciprocity.RegularWeight.PadicHodgeTheory.PotentiallyCrystalline.FiniteHodgeTateWeights
import ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.ParameterInduction
noncomputable section
open NumberField ArtinAllFieldsProofs.Top Polynomial
namespace ArtinAllFields.GaloisLifts.Classicality₂.BalancedEigensystem
open DworkFamily.St (Ql Zb)
open AdelicSymplecticBasics (Pl)
variable {p n N : ℕ} [Fact p.Prime] {K : DworkFamily.St.Fld} [NumberField K] {v : Pl K} {S : Finset (Pl K)}

structure IsPoly (v : Pl K) (e : Fin (n + 1) → ℂ) (Q : ℂ[X]) : Prop where
  monic : Q.IsMonicOfDegree (n + 1)
  coeff (i : Fin (n + 1)) : Q.coeff (n - i) = (-1) ^ (i.1 + 1) * (Ideal.absNorm v.asIdeal : ℂ) ^ (i.1 + 1).choose 2 * e i

lemma IsPoly.iff {e e' : Fin (n + 1) → ℂ} {Q Q'} (h : IsPoly v e Q) (h' : IsPoly v e' Q') : Q = Q' ↔ ∀ i, e i = e' i := by
  refine ⟨fun q i => ?_, fun q => Polynomial.ext fun j => ?_⟩
  · simpa [← q, h.coeff, Ideal.absNorm_eq_zero_iff, v.ne_bot] using h'.coeff i
  rcases le_or_gt j n with l | l
  · obtain ⟨i, rfl⟩ : ∃ i : Fin (n + 1), n - i = j := ⟨⟨n - j, by omega⟩, Nat.sub_sub_self l⟩
    rw [h.coeff, h'.coeff, q]
  · exact h.monic.coeff_eq h'.monic l

lemma sq_root (v : Pl K) : ((√(RamanujanSelberg.q v) : ℝ) : ℂ) ^ 2 = Ideal.absNorm v.asIdeal := by
  exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (Ideal.absNorm v.asIdeal))

lemma hecke_eq (A : Multiset ℂ) : RegularReciprocity.St.heckePoly n v A = ((A.map (((√(RamanujanSelberg.q v) : ℝ) : ℂ) ^ n • ·)).map (X - C ·)).prod := by
  simp [RegularReciprocity.St.heckePoly]

lemma isPoly_hecke {A : Multiset ℂ} (h : A.card = n + 1) : IsPoly v (fun i : Fin (n + 1) => UnitaryTraceFormula.ev v (n + 1) (i + 1) A) (RegularReciprocity.St.heckePoly n v A) := by
  rw [hecke_eq]
  refine ⟨⟨by rw [natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map, h], monic_multisetProd_X_sub_C _⟩, fun ⟨i, l⟩ => ?_⟩
  have q : (SymplecticTransfer.qv v : ℂ) ^ (2⁻¹ : ℂ) = (√(RamanujanSelberg.q v) : ℝ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (x := RamanujanSelberg.q v) (Nat.cast_nonneg _)]; congr 1; simp
  have e : 2 * (i + 1).choose 2 + (i + 1) * (n + 1 - (i + 1)) = n * (i + 1) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ l)
    have := Nat.add_one_mul_choose_eq i 1
    simp at this ⊢; linarith
  rw [Multiset.prod_X_sub_C_coeff _ (by simp [h]; omega), Multiset.card_map, h, show n + 1 - (n - i) = i + 1 by omega, ← Multiset.pow_smul_esymm,
    UnitaryTraceFormula.ev, div_eq_mul_inv, Complex.cpow_nat_mul, q, ← sq_root, ← pow_mul, ← e, smul_eq_mul]
  ring

lemma exists_roots (v : Pl K) (e : Fin (n + 1) → ℂ) : ∃ A : Multiset ℂ, A.card = n + 1 ∧ ∀ i, e i = UnitaryTraceFormula.ev v (n + 1) (i + 1) A := by
  have ex (c : Fin (n + 1) → ℂ) : ∃ Q : ℂ[X], Q.IsMonicOfDegree (n + 1) ∧ ∀ i : Fin (n + 1), Q.coeff (n - i) = c i :=
    ⟨X ^ (n + 1) + ofFn (n + 1) (c ·.rev), (isMonicOfDegree_X_pow ℂ _).add_right (ofFn_natDegree_lt (by omega) _), fun i => by
      rw [coeff_add, coeff_X_pow, if_neg (by omega), zero_add, ofFn_coeff_eq_val_of_lt _ (by omega)]
      exact congrArg c (Fin.ext (by simp; omega))⟩
  obtain ⟨Q, h⟩ : ∃ Q, IsPoly v e Q := (ex fun i => (-1) ^ (i.1 + 1) * (Ideal.absNorm v.asIdeal : ℂ) ^ (i.1 + 1).choose 2 * e i).imp fun _ h => ⟨h.1, h.2⟩
  have ne : ((√(RamanujanSelberg.q v) : ℝ) : ℂ) ≠ 0 := ne_zero_pow two_ne_zero (by simp [sq_root, Ideal.absNorm_eq_zero_iff, v.ne_bot])
  obtain ⟨A, hA⟩ := Multiset.map_surjective_of_surjective (mul_left_surjective₀ (pow_ne_zero n ne)) Q.roots
  have c : A.card = n + 1 := by rw [← h.monic.1, (IsAlgClosed.splits Q).natDegree_eq_card_roots, ← hA, Multiset.card_map]
  exact ⟨A, c, (h.iff (isPoly_hecke c)).1 (by simp only [hecke_eq, smul_eq_mul, hA]; exact (IsAlgClosed.splits Q).eq_prod_roots_of_monic h.monic.2)⟩

variable [IsTotallyComplex K]

lemma sph_of (hN : 0 < N) {L : ArithmeticGroupCohomology.Level ℂ (ArithmeticGroupCohomology.GLa K N)} {T : Type} [CommRing T] [Algebra ℂ T] {a : L.Act T} {θ : T →ₐ[ℂ] ℂ} (hL : ArtinGalois.RCt.IsLevelOutsideGL L S)
    {P : AutomorphicRepresentationsGL.Cusp K (Fin N)} (h : ArtinGalois.RCt.LocEig a θ P) (hv : v ∉ S) : (P.loc v).Sph ∧ (AutomorphicTensorProduct.sat (P.loc v)).card = N ∧
      ∀ j ≤ N, ∀ t, ArtinGalois.RCt.IsSphericalHeckeOperatorGL a v j t → θ t = UnitaryTraceFormula.ev v N j (AutomorphicTensorProduct.sat (P.loc v)) := by
  obtain ⟨y, y0, fix, eig⟩ := h v
  obtain ⟨J, -, hK, hJ⟩ := hL.prod
  obtain ⟨J', -, hJ', hχ⟩ := hL.ker
  have hy (k) (hk : k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N)) : (P.loc v).π k y = y := by
    have m : ArithmeticGroupCohomology.localToAdelicGL v k ∈ L.K := by rw [hK]; exact AutomorphicCohomology.DoubleCosetOrbitIsotypic.loc_mem J (by rwa [hJ v hv])
    rw [fix k m, hχ ⟨_, m⟩ (AutomorphicCohomology.DoubleCosetOrbitIsotypic.loc_mem J' (by rwa [hJ' v hv]))]; simp
  have c := (UnitaryTraceFormula.localTraceProperties_holds UnitaryTraceFormula.os0 UnitaryTraceFormula.hL0 K N v hN (P.loc v) (LocalHarmonicAnalysis.locAll.1 K N P v).1.1).2.2.2.2.2.2.2 ⟨y, y0, hy⟩
  refine ⟨⟨y, y0, hy⟩, by casesm* _ ∧ _; assumption, fun j l t ht => ?_⟩
  have f := (UnitaryTraceFormula.hL0 UnitaryTraceFormula.os0 K v N (UnitaryTraceFormula.tk v N j)).1
  have e := eig t (ArithmeticGroupCohomology.dbl ℂ (.id _) (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) (UnitaryTraceFormula.tk v N j)) (by rw [← AutomorphicCohomology.DoubleCosetOrbitIsotypic.dbl_map _ _ _ f]; exact ht)
  rw [AutomorphicCohomology.DoubleCosetOrbitIsotypic.act_dbl _ _ _ f] at e
  exact smul_left_injective ℂ y0 (e.symm.trans (c.2.2.2.2.1 y ((Representation.mem_invariants _ _).2 fun u => hy u u.2) j l))

end ArtinAllFields.GaloisLifts.Classicality₂.BalancedEigensystem
