import Functoriality.SmallRank.GaloisRepresentations.CompatibleSystemsCM.Defs
import Functoriality.SmallRank.ClassFieldTheory.AlgebraicHeckeCharacters.AbelianCase
import Functoriality.SmallRank.EllipticCurves.RealJInvariant.AutomorphicInduction
import Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.IntermediateStatements
import Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
import Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Frobenius
import Functoriality.SmallRank.ClassFieldTheory.Reciprocity.FirstInequality
import Functoriality.SmallRank.GaloisRepresentations.Basics.SatakeClasses
import Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Functoriality.SmallRank.ClassFieldTheory.Reciprocity.ArtinReciprocity
import Functoriality.SmallRank.LFunctions.Hecke.FunctionalEquation
import Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.ImageIrreducibility
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace DerivedPatching.CompatibleSystemDichotomy
open AutomorphicRepresentationsGL (Hecke)
open WeilDeligneTheory (IdeleGroup₄ principalIdele₄)
open EllipticTateModule (normOfPlaceUnder)
open ModularityOverCMFields.AlgebraicHeckeCharacter
variable {k M N : Fld} [NumberField k] {a : Ideal Zb → M} {B : Finset ℕ} {Φ : Finset (k →+* Qb)} {μ : IdeleGroup₄ k →* Qbˣ}

def w0 : WeierstrassCurve Qb := ⟨0, 0, 0, 0, 0⟩

theorem no_good (P : Ideal Zb) (b : ℤ) : ¬ EllipticTateModule.GoodAt k w0 P b := by
  rintro ⟨O, C, W', -, -, g, -⟩
  have h := g.int.Δ
  rw [WeierstrassCurve.variableChange_Δ] at h
  simp [w0, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈] at h

theorem algebraic_character_of_frobenius_root_character (h : K.IsAlgebraicFrobeniusRootCharacter k M a B Φ μ) : ModularityOverCMFields.M.IsAlgebraicIdeleCharacter k w0 Φ μ :=
  ⟨h.opn, h.principalValue, fun P _ b _ _ g => absurd g (no_good P b)⟩

theorem ex_off (S : Finset ℕ) : ∃ P : Ideal Zb, P.IsMaximal ∧ Off S P := by
  obtain ⟨p, hp0, hp1⟩ := Nat.exists_infinite_primes (S.sup id + 1)
  obtain ⟨P, hP, hpP⟩ := EllipticTateModule.CMCurveGaloisSide.ex_P hp1
  refine ⟨P, hP, fun q hq hq' hqP => ?_⟩
  have ne : q ≠ p := fun e => by
    have : q ≤ S.sup id := Finset.le_sup (f := id) hq
    omega
  obtain ⟨u, v, e⟩ : IsCoprime (q : ℤ) (p : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hq' hp1).2 ne)
  refine hP.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  have e2 := congrArg (Int.cast : ℤ → Zb) e
  push_cast at e2
  rw [← e2]
  exact P.add_mem (P.mul_mem_left _ hqP) (P.mul_mem_left _ hpP)

theorem ext_gen {F L C : Type} [Field F] [Field L] [Field C] [IsAlgClosed C] [Algebra F L]
    [Algebra.IsAlgebraic F L] (s : F →+* C) : ∃ σ : L →+* C, ∀ x, σ (algebraMap F L x) = s x := by
  let _ := s.toAlgebra
  exact ⟨(IsAlgClosed.lift : L →ₐ[F] C).toRingHom, fun x => AlgHom.commutes _ x⟩

theorem ext_emb (s : M →+* ℂ) : ∃ σ : Qb →+* ℂ, ∀ x : M, σ (x : Qb) = s x := by
  have : Algebra.IsAlgebraic M Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) M
  exact ext_gen s

theorem good' (σ : Qb →+* ℂ) (h : K.IsAlgebraicFrobeniusRootCharacter k M a B Φ μ) {P : Ideal Zb} (hP : P.IsMaximal) (hO : Off B P) :
    (etaA σ (algebraic_character_of_frobenius_root_character h)).Unr (PolarisedDeformation.pt k P hP).v ∧ (heckeCharacterOfAlgebraicMulAbsInv σ (algebraic_character_of_frobenius_root_character h)).Unr (PolarisedDeformation.pt k P hP).v ∧
    ((etaA σ (algebraic_character_of_frobenius_root_character h)).loc (PolarisedDeformation.pt k P hP).v (SymplecticTransfer.unif _) : ℂ) * (heckeCharacterOfAlgebraicMulAbsInv σ (algebraic_character_of_frobenius_root_character h)).loc (PolarisedDeformation.pt k P hP).v (SymplecticTransfer.unif _) = normOfPlaceUnder k P ∧
    ((etaA σ (algebraic_character_of_frobenius_root_character h)).loc (PolarisedDeformation.pt k P hP).v (SymplecticTransfer.unif _) : ℂ) + (heckeCharacterOfAlgebraicMulAbsInv σ (algebraic_character_of_frobenius_root_character h)).loc (PolarisedDeformation.pt k P hP).v (SymplecticTransfer.unif _) =
      σ (a P : Qb) := by
  have G := h.good P (PolarisedDeformation.pt k P hP).v hP (PolarisedDeformation.pt k P hP).ov hO
  refine ⟨fun u hu => Units.ext ?_, fun u hu => Units.ext ?_, ?_⟩
  · rw [loc_firstHeckeCharacter, (G u).1 (valued_eq_one_of_norm_eq_one _ hu)]; simp
  · rw [loc_heckeCharacterOfAlgebraicMulAbsInv, (G u).1 (valued_eq_one_of_norm_eq_one _ hu), hu]; simp
  · have q := (G (SymplecticTransfer.unif _)).2 (valued_unif_eq_exp_neg_one _)
    have qv : (SymplecticTransfer.qv (PolarisedDeformation.pt k P hP).v : ℝ) = (normOfPlaceUnder k P : ℝ) := EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.qv_pt_eq_qP P hP
    have hQ : ((‖(SymplecticTransfer.unif (PolarisedDeformation.pt k P hP).v).val‖ : ℝ) : ℂ)⁻¹ = (normOfPlaceUnder k P : ℂ) := by
      rw [SymplecticTransfer.norm_unif, Complex.ofReal_inv, inv_inv, qv]; push_cast; rfl
    rw [loc_firstHeckeCharacter, loc_heckeCharacterOfAlgebraicMulAbsInv, hQ]
    have e := congrArg σ q
    simp only [map_add, map_sub, map_mul, map_pow, map_inv₀, map_natCast, map_zero] at e
    generalize σ (μ (WeilDeligneTheory.R.atF (PolarisedDeformation.pt k P hP).v (SymplecticTransfer.unif _)) : Qb) = x at e ⊢
    have i : x * x⁻¹ = 1 := mul_inv_cancel₀ fun z => by
      simp [z] at e; have := EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.q_pos k P hP; omega
    constructor
    · linear_combination (normOfPlaceUnder k P : ℂ) * i
    · linear_combination x * e + (σ (a P : Qb) - x⁻¹) * i

theorem pure_wt' [IsCMField k] {N : Fld} {B' : Finset ℕ} {b : ℕ} (D : K.Dat k M N a B b) (σ : Qb →+* ℂ) (s : M →+* ℂ)
    (hs : ∀ x : M, σ (x : Qb) = s x) (h : K.IsAlgebraicFrobeniusRootCharacter k M a B' Φ μ) (τ : k →+* ℂ) :
    wt σ Φ τ + wt σ Φ (AutomorphicRepresentationsGL.conjugation₂ τ) = 1 := by
  obtain ⟨P, hP, hO⟩ := ex_off (B ∪ B')
  have o1 : Off B P := fun p m => hO p (Finset.mem_union_left _ m)
  have o2 : Off B' P := fun p m => hO p (Finset.mem_union_right _ m)
  obtain ⟨-, -, m, t⟩ := good' σ h hP o2
  rw [hs] at t
  have n := D.pure P hP o1 s ((etaA σ (algebraic_character_of_frobenius_root_character h)).loc (PolarisedDeformation.pt k P hP).v (SymplecticTransfer.unif _) : ℂ) (by
    rw [← t, ← m]; ring)
  refine EllipticTateModule.UnitaryHeckeCharacterCM.UnitaryHeckeCharacter.add_conj_eq_one_of_norm_sq_eq (alg_A σ (algebraic_character_of_frobenius_root_character h)) hP ?_ τ
  have q0 : (0 : ℝ) ≤ normOfPlaceUnder k P := by positivity
  exact (congrArg (· ^ 2) n).trans (Real.sq_sqrt q0)

theorem exists_cuspForm_of_unitary_rank_one (π : AutomorphicRepresentationsGL.Cusp k (Fin 1)) (hu : π.Unitary) : ∃ φ : RamanujanSelberg.G k 1 → ℂ, RamanujanSelberg.IsCuspForm φ ∧
    (∀ τ, RamanujanSelberg.HasInfinitesimalCharacter τ φ (π.inf τ)) ∧ ∀ v, (π.loc v).Sph → RamanujanSelberg.Sat v φ (AutomorphicTensorProduct.sat (π.loc v)) := by
  obtain ⟨f, e, hs, hi⟩ := RamanujanSelberg.up k (⟨⟨1, π⟩, one_pos, hu⟩ : AutomorphicRepresentationsGL.UC k)
  obtain ⟨n, p, φ, c⟩ := f
  obtain rfl : n = 1 := e
  exact ⟨φ, c, hi, hs⟩

theorem normalized_roots_mul_eq_one_and_add_eq {q : ℕ} (hq : 0 < q) {A B t : ℂ} (m : A * B = q) (s : A + B = t) :
    ((((√(q : ℝ))⁻¹ : ℝ) : ℂ) * A) * ((((√(q : ℝ))⁻¹ : ℝ) : ℂ) * B) = 1 ∧
    ((√(q : ℝ) : ℝ) : ℂ) * ((((√(q : ℝ))⁻¹ : ℝ) : ℂ) * A + (((√(q : ℝ))⁻¹ : ℝ) : ℂ) * B) = t := by
  have s0 : (√(q : ℝ)) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hq)).ne'
  have s1 : ((√(q : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast s0
  have s2 : ((√(q : ℝ) : ℝ) : ℂ) ^ 2 = q := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; simp
  push_cast
  constructor
  · rw [mul_mul_mul_comm, m, ← s2]
    field_simp
  · rw [← mul_add, ← s]
    field_simp

theorem q_eq (P : Ideal Zb) (hP : P.IsMaximal) : RamanujanSelberg.q (PolarisedDeformation.pt k P hP).v = normOfPlaceUnder k P := by
  rw [RamanujanSelberg.q, ← (PolarisedDeformation.pt k P hP).ov]
  rfl

end DerivedPatching.CompatibleSystemDichotomy
end
end
