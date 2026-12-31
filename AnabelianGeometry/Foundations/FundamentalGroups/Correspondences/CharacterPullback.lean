import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.ConstantsFinite
import AnabelianGeometry.Foundations.Valuations.ResidueNorm.InertiaConjugation
import AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact
import AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.FrobeniusExtension
import AnabelianGeometry.Foundations.FunctionFields.DivisorNorm.Restriction
import AnabelianGeometry.Foundations.FundamentalGroups.ProLQuotient.AdmissibleSubgroups
import AnabelianGeometry.Foundations.Statements.KummerTheory.LocalCharacters
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.LocalizedPolynomialRing
import AnabelianGeometry.Foundations.FundamentalGroups.AffineTowerLinear.Defs
import AnabelianGeometry.Foundations.Curves.ConstantExtension.Defs02
import AnabelianGeometry.Foundations.FieldTheory.FiniteFields.CloseRoot
import AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.Statement

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [CharP K p]

theorem charP_algebraicClosure_base : CharP (HE.Cl K) p :=
  charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p

theorem const_mem_of_mem_constants {c : HE.Cl K} (hc : c ∈ HE.kSet (K := K) p) (w : ValuationSubring (HE.Cl K)) : c ∈ w := by
  haveI := charP_algebraicClosure_base (K := K) p
  obtain ⟨n, hn, h⟩ := hc
  exact (w.valuation_le_one_iff c).1 (CloseRootValuation.val_le p w hn h)

theorem frobenius_apply_of_mem_kSet {g : HE.GK K} {w : ValuationSubring (HE.Cl K)} {n : ℕ} (hF : HE.Fr p g w n)
    {c : HE.Cl K} (hc : c ∈ HE.kSet (K := K) p) : g c = c ^ p ^ n := by
  haveI := charP_algebraicClosure_base (K := K) p
  obtain ⟨m, hm, h⟩ := hc
  have hcw : c ∈ w := const_mem_of_mem_constants p ⟨m, hm, h⟩ w
  have h1 : (g c) ^ p ^ m = g c := by rw [← map_pow, h]
  have h2 : (c ^ p ^ n) ^ p ^ m = c ^ p ^ n := by rw [← pow_mul, mul_comm, pow_mul, h]
  exact CloseRootValuation.eq_of_close p w hm hm h1 h2 (hF.2.2 c hcw)

end AffineCurveCorrespondences
end G
end PadicSections

end
