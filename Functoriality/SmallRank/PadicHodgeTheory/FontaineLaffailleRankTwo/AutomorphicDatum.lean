import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.UnramifiedGradedModules
import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Defs
import Functoriality.SmallRank.GaloisRepresentations.Patching.HeckeOperatorTransport
import Functoriality.SmallRank.GaloisRepresentations.Patching.BallsAndConductor
import Functoriality.SmallRank.GaloisRepresentations.Patching.AutomorphyCongruence
import Functoriality.SmallRank.GaloisRepresentations.Patching.TypeAndCoefficientField
import Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems IsLocalRing RankTwoModularityLifting

noncomputable section
namespace TotallyRealModularity.FontaineLaffaille.c
variable {l a : ℕ} [Fact l.Prime] {K : Fld}

section aut
open RankTwoModularityLifting.DefiniteUnitaryAutomorphy
theorem exists_inertia_map_primitiveRoot_eq {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) {z z' : Qb}
    (hz : IsPrimitiveRoot z l) (hz' : IsPrimitiveRoot z' l) : ∃ h ∈ Ine P, h z = z' := by
  obtain ⟨g, -, e⟩ := A2.conj_dec hP hl hz hz'
  obtain ⟨h, hh, eh⟩ := EllipticTateModule.InertiaCyclotomicReciprocity.cyclotomic_surjective_on_inertia P hP hl (EllipticTateModule.ez l g)
  refine ⟨h, hh, ?_⟩
  have hz1 : z ^ l ^ 1 = 1 := by rw [pow_one]; exact hz.pow_eq_one
  have e1 := cyclotomicCharacter.spec l (L := Qb) (n := 1) g.toRingEquiv z hz1
  have e2 := cyclotomicCharacter.spec l (L := Qb) (n := 1) h.toRingEquiv z hz1
  have eh' : cyclotomicCharacter Qb l h.toRingEquiv = cyclotomicCharacter Qb l g.toRingEquiv := eh
  rw [eh'] at e2
  exact (e2.trans e1.symm).trans e

variable [NumberField K] (ι : Ql l ≃+* ℂ)

end aut

end TotallyRealModularity.FontaineLaffaille.c
