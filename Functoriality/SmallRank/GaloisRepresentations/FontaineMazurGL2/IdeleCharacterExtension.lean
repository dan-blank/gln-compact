import Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.HeckeCharacterExtension
import Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.GeometricSideVanishing
open scoped NumberField Topology Classical ComplexConjugate
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A IsDedekindDomain NumberField Filter WithZero QuaternionJacquetLanglands.HeckeCharacterExtension₃ BaseChangeAndInduction.QuadraticCharacterInduction
open AutomorphicRepresentationsGL (FiniteAdeles₄ Hecke ev afH plE completionTransportEquiv localIdeleEmbedding₂ jIH)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealModularity.IdeleCharacterExtension₃
theorem ker_open {K : Type} [Field K] [NumberField K] (c : (FiniteAdeles₄ K)ˣ →* ℂˣ) (hc : Continuous c) :
    IsOpen (c.ker : Set (FiniteAdeles₄ K)ˣ) := by
  obtain ⟨B, oB, sB, -⟩ := sub_small (K := K) (s := {t | ‖(c t : ℂ) - 1‖ < 1 / 2})
    ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp))
  exact Subgroup.isOpen_mono (H₁ := B)
    (fun t ht => Units.ext (WeilDeligneTheory.F.no_small fun k => by simpa using sB (pow_mem ht k))) oB
variable {F L : Type} [Field F] [NumberField F] [IsTotallyReal F] [Field L] [NumberField L] [IsCMField L] [Algebra F L]
variable (L) in
def cc : L ≃+* L := (IsCMField.complexConj L).toRingEquiv
end TotallyRealModularity.IdeleCharacterExtension₃
