import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.ResidualTwist
import Functoriality.SmallRank.Statements.FontaineMazur.ParallelEvenWeight
import Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.LiftingAtRepresentatives
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.StableLattice
import Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizedPairs
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial IsDedekindDomain
noncomputable section
namespace TotallyRealModularity.ResidualTwistData
open TotallyRealModularity.G
variable {l : ℕ} [Fact l.Prime]

theorem th_val (c : ℤ) (g : G) : ((th l c g : Ol l) : Ql l) = eps l g ^ c := by
  rw [← WeilDeligneTheory.A.coe_integralUnit_inclusion, th, map_zpow, Units.val_zpow_eq_zpow_val, WeilDeligneTheory.A.coe_integralUnit_inclusion, WeilDeligneTheory.A.coe_integralCyclotomicCharacter]

theorem gen_tw (r : Rep 2 (Ol l)) (c : ℤ) (g : G) :
    (gen (TensorProductLifting.tw r (th l c)) g).val = eps l g ^ c • (gen r g).val := by
  rw [← th_val]; exact map_tw _ r _ g

theorem rep_t {H : Subgroup G} {r : Rep 2 (Ol l)} (h : IsRep H r) (c : ℤ) : IsRep H (TensorProductLifting.tw r (th l c)) :=
  AutomorphicRepresentationsGL.rep_tw h (WeilDeligneTheory.A.isWeilCharacter_zpow WeilDeligneTheory.A.isWeilCharacter_integralCyclotomicCharacter c)

theorem sr1 (z t : ℂ) : (X - C z).scaleRoots t = X - C (t * z) := by
  ext i
  rcases i with _ | _ | i <;> simp [coeff_X, coeff_C, mul_comm]

theorem scaleRoots_prod_X_sub_C (a : Multiset ℂ) (b : ℂ → ℂ) (t : ℂ) :
    ((a.map fun z => X - C (b z)).prod).scaleRoots t = (a.map fun z => X - C (t * b z)).prod := by
  induction a using Multiset.induction_on with
  | empty => simp
  | cons x a ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rw [mul_scaleRoots_of_noZeroDivisors, ih, sr1]

theorem sr2 (a b t : ℂ) : (X ^ 2 - C a * X + C b : ℂ[X]).scaleRoots t = X ^ 2 - C (t * a) * X + C (t ^ 2 * b) := by
  have nd : (X ^ 2 - C a * X + C b : ℂ[X]).natDegree = 2 := by
    have := natDegree_quadratic (R := ℂ) (a := 1) (b := -a) (c := b) one_ne_zero
    simpa [sub_eq_add_neg] using this
  ext i
  rw [coeff_scaleRoots, nd]
  rcases i with _ | _ | _ | i <;> simp [coeff_X, coeff_C, -map_mul, -map_pow] <;> ring

theorem charpoly_map_eq_prod_of_twist (ι : Ql l ≃+* ℂ) {M N : Matrix (Fin 2) (Fin 2) (Ql l)} {t : Ql l} (e : M = t • N) {a : Multiset ℂ} {b : ℂ}
    (h : N.charpoly.map ι.toRingHom = (a.map fun z => X - C (b * z)).prod) :
    M.charpoly.map ι.toRingHom = (a.map fun z => X - C (ι t * b * z)).prod := by
  have e1 : M.charpoly.map ι.toRingHom = (N.charpoly.map ι.toRingHom).scaleRoots (ι t) := by
    rw [e, Matrix.charpoly_fin_two, Matrix.charpoly_fin_two]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, sr2,
      Matrix.trace_smul, Matrix.det_smul, Fintype.card_fin]
    simp
  rw [e1, h, scaleRoots_prod_X_sub_C a (fun z => b * z)]
  simp only [mul_assoc]

theorem sq_pow (q m : ℕ) : (q : ℂ) ^ m * ((√(q : ℝ) : ℝ) : ℂ) = ((√(q : ℝ) : ℝ) : ℂ) ^ (2 * m + 1) := by
  have e : (q : ℂ) = ((√(q : ℝ) : ℝ) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
    simp
  rw [pow_succ, pow_mul]
  nth_rw 1 [e]

theorem frob_of (ι : Ql l ≃+* ℂ) (m : ℕ) {F : Fld} [NumberField F] {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P)
    {r : Rep 2 (Ol l)} {π : AutomorphicRepresentationsGL.Cusp F (Fin 2)} {s : G} (hs : IsFrob F P s)
    (h : (gen (TensorProductLifting.tw r (th l (m : ℤ))) s⁻¹).val.charpoly.map ι.toRingHom = TotallyRealModularity.hp2 π P hP) :
    (gen r s⁻¹).val.charpoly.map ι.toRingHom = ((AutomorphicTensorProduct.sat (π.loc (PolarisedDeformation.pt F P hP).v)).map fun z =>
      X - C (((√(GaloisComparison.qq F P : ℝ) : ℝ) : ℂ) ^ (2 * m + 1) * z)).prod := by
  have q := LocalLiftingRing.B.eps_frob hP hl hs
  have e : (gen r s⁻¹).val = eps l s ^ m • (gen (TensorProductLifting.tw r (th l (m : ℤ))) s⁻¹).val := by
    rw [gen_tw, smul_smul, zpow_natCast, ← mul_pow, ← LocalLiftingRing.B.eps_mul, mul_inv_cancel, GaloisComparison.eps_one]
    simp
  have := charpoly_map_eq_prod_of_twist ι e h
  rw [this, q]
  simp only [map_pow, map_natCast, sq_pow]
end TotallyRealModularity.ResidualTwistData
end
end
