import Functoriality.SmallRank.Statements.AutomorphyLifting.Polarised
import Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.CMFieldStatement
import Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.CuspFormInfinityType
import Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.Lemmas
import Functoriality.SmallRank.GaloisRepresentations.Adequacy.CocyclesModuloScalars
import Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.KroneckerProduct
import Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.ModelOverSubfield
import Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.AttachedBaseChange
import Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.Statement
import Functoriality.SmallRank.GaloisRepresentations.Patching.Statement
import Functoriality.SmallRank.GaloisRepresentations.Basics.FrobeniusEigenvalues
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.Defs
import Functoriality.SmallRank.Statements.FontaineMazur.RegularWeights
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField IsDedekindDomain Polynomial
open scoped Matrix

noncomputable section
namespace AutomorphyLifting.AdequacyTraceCongruence
variable {l n : ℕ} [Fact l.Prime]

theorem hp_eq (hn : 0 < n) {K : Fld} [NumberField K] (π : AutomorphicRepresentationsGL.Cusp K (Fin n)) {P : Ideal Zb} (hP : P.IsMaximal)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v.asIdeal = P.under (𝓞 K)) :
    E.hp π (E.hf n) P hP = LiftingStatements.normalisedHeckePolynomial n v (AutomorphicTensorProduct.sat (π.loc (PolarisedDeformation.pt K P hP).v)) := by
  unfold E.hp LiftingStatements.normalisedHeckePolynomial
  rw [← UnitaryTraceFormula.WeakGaloisSubfieldModel.cpow_half_eq_sqrt_pow hn (q := RamanujanSelberg.q v) (Nat.cast_nonneg _), DworkFamily.SatakeParameterLemmas.q_eq hv]
  have e : ((E.hf n : ℤ) : ℂ) = (n : ℂ) - 1 := by
    simp [E.hf, Nat.cast_sub hn]
  rw [e]
  simp

end AutomorphyLifting.AdequacyTraceCongruence
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField IsDedekindDomain Polynomial Filter
open scoped Matrix

noncomputable section
namespace AutomorphyLifting.AdequacyTraceCongruence
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F]

theorem plE_refl (v : RamanujanSelberg.Pl F) : AutomorphicRepresentationsGL.plE (RingEquiv.refl F).symm v = v :=
  HeightOneSpectrum.ext (Ideal.ext fun a => AutomorphicRepresentationsGL.over_placeTransport (RingEquiv.refl F).symm v a)

theorem model (f : RamanujanSelberg.Form F) (h1 : UnitaryTraceFormula.RegAlg f) (h2 : UnitaryTraceFormula.ConjSelfDual f) : ∃ π : AutomorphicRepresentationsGL.Cusp F (Fin f.n),
    PolarisedDeformation.IsUnitaryConjSelfDual π ∧ π.IsRegularAlgebraicConjSelfDual ∧ (∀ v a, RamanujanSelberg.Sat v f.φ a → (π.loc v).Sph ∧ AutomorphicTensorProduct.sat (π.loc v) = a) ∧
    ∀ (τ : F →+* ℂ) m, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ m → π.inf τ = m := by
  obtain ⟨π, hU, hs, hi⟩ := UnitaryTraceFormula.WeakGaloisSubfieldModel.model1 (RingEquiv.refl F) f
  have c := UnitaryTraceFormula.WeakGaloisSubfieldModel.conj_eq_dual_of_conjSelfDual _ f π hU hs h2
  refine ⟨π, ⟨hU, _, c⟩, ⟨UnitaryTraceFormula.WeakGaloisSubfieldModel.regularAlgebraic_of_regAlg _ f π hi h1, c⟩, fun v a h => ?_, fun τ m h => hi τ m h⟩
  have := hs v a h
  rwa [plE_refl] at this

end AutomorphyLifting.AdequacyTraceCongruence
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField IsDedekindDomain Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting.X
namespace AttachedRepRestriction
variable {l : ℕ} [Fact l.Prime]

theorem hp_HP {n : ℕ} (hn : 0 < n) {K : Fld} [NumberField K] (π : Cusp K (Fin n)) {P : Ideal Zb} (hP : P.IsMaximal)
    (v : HeightOneSpectrum (𝓞 K)) (hv : v.asIdeal = P.under (𝓞 K)) (s : Multiset ℂ)
    (e : AutomorphicTensorProduct.sat (π.loc (PolarisedDeformation.pt K P hP).v) = s) : AutomorphyLifting.E.hp π (AutomorphyLifting.E.hf n) P hP = UnitaryTraceFormula.NormalizedHeckePolynomial n v s := by
  have e1 : UnitaryTraceFormula.NormalizedHeckePolynomial n v s = LiftingStatements.normalisedHeckePolynomial n v s := by
    unfold UnitaryTraceFormula.NormalizedHeckePolynomial LiftingStatements.normalisedHeckePolynomial
    rw [← UnitaryTraceFormula.WeakGaloisSubfieldModel.cpow_half_eq_sqrt_pow hn (q := RamanujanSelberg.q v) (Nat.cast_nonneg _)]
    rfl
  rw [e1, ← e, AutomorphyLifting.AdequacyTraceCongruence.hp_eq hn π hP hv]

theorem exists_att_semisimple_of_selfDual (hW : UnitaryTraceFormula.GaloisTotallyRealSelfDual) {K : Fld} [NumberField K] [IsTotallyReal K] (ι : Ql l ≃+* ℂ) {n : ℕ} (hn : 0 < n)
    (π : Cusp K (Fin n)) (ra : π.IsRegularAlgebraic) (d : π.dual = π) :
    ∃ r : Rep n (Ol l), AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf n) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen r) := by
  obtain ⟨r, hr, ss, hF⟩ := hW K l ι n π hn ra d
  obtain ⟨B, hB⟩ := PolarisedDeformation.ka.sph_AE π
  refine ⟨r, ⟨hr, insert l B, fun P hP ho => ?_⟩, ss⟩
  have s := hB P hP fun p hp => ho p (Finset.mem_insert_of_mem hp)
  have hl : (l : Zb) ∉ P := ho l (Finset.mem_insert_self _ _) Fact.out
  have hw : (PolarisedDeformation.pt K P hP).v ∉ UnitaryTraceFormula.ovP K l := fun hm => hl (by
    have : algebraMap (𝓞 K) Zb (l : 𝓞 K) ∈ P := hm
    simpa using this)
  obtain ⟨_, s1⟩ := s
  refine ⟨⟨hP, s1⟩, ?_⟩
  rw [hp_HP hn π hP (PolarisedDeformation.pt K P hP).v rfl _ rfl]
  exact hF _ ⟨P, hP, rfl⟩ hw s1

end AttachedRepRestriction

end AutomorphyLifting.X
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField IsDedekindDomain Polynomial Filter
open scoped Matrix

noncomputable section
namespace DworkFamily.WeakInductionSupercuspidal

variable {F : Fld} [NumberField F]

theorem inf_w0 {l n : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) {π : AutomorphicRepresentationsGL.Cusp F (Fin n)} (h : π.Wt 0) :
    InfMu ι (fun _ => (Multiset.range n).map fun k : ℕ => (k : ℤ)) π := fun j => by
  rw [(PolarisedDeformation.kb.weight_zero_iff_arith_progression_one π).1 h, DworkFamily.T.apM_one, Multiset.map_map]
  exact Multiset.map_congr rfl fun k _ => by simp

end DworkFamily.WeakInductionSupercuspidal

end
end
