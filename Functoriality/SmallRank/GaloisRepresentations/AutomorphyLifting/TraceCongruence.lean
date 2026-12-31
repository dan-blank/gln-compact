import Functoriality.SmallRank.Statements.AutomorphyLifting.Polarised
import Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.HarrisTrickStatement
import Functoriality.SmallRank.Statements.CMFields.InductionDescent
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
