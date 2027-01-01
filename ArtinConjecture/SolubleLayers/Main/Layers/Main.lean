import ArtinConjecture.SolubleLayers.Main.Layers.Defs
import ArtinConjecture.SolubleLayers.Main.Layers.WeakBaseChange
open NumberField
namespace ArtinSoluble.Main.Wide
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction ArtinGalois.AutomorphicParameterComparison

structure Nodes : Prop extends In where
  funSum : FunSum
  funGam : FunGam
  conv : ArtinGalois.ConverseTheoremRankAtLeastTwo.ConverseTheoremRankGeTwo
  cond : CondInd2
  swap : LocalTwistFactorExchange
  wdb : ArtinGalois.EL.WDb
  wdc : ArtinGalois.EL.WDc
  ranks : ArtinGalois.FamilyRanksAndTraces.Ranks
  e22 : ParameterEqOfGammaFactorEq
  e23 : WeakInductionBaseChangeTransfer
  exactOf : ExactOf
  strongArtinUnderHypothesis : StrongArtinOfHypothesis
  monomialFactorComparison₂ : MonomialFactorComparison
  sa : StrongArtinTransfer
  ib : InductionBaseChangeTransfer

namespace Nodes
variable (I : Nodes)
include I

theorem weakBC {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {p} (t : TemperedOfBoundedAbovePrime K p) :
    (∀ f : RamanujanSelberg.Form K, Sph f.φ → ∃ S : RamanujanSelberg.RealIsobaricSum F, WeakInd f S) → ∀ f : RamanujanSelberg.Form F, Sph f.φ → ∃ S : RamanujanSelberg.RealIsobaricSum K, WeakBC f S :=
  WeakBaseChange₂.weakBC I.main I.base I.ops I.funSum I.conv I.toIn I.cond I.swap I.e23 I.wdb I.wdc I.ranks K t

end Nodes
end ArtinSoluble.Main.Wide
