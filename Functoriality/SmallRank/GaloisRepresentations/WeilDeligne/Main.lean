import Functoriality.SmallRank.PadicHodgeTheory.HodgeTate.Subcharacters
import Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.GaloisCompatibility
import Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.LFactorSpecial
import Functoriality.SmallRank.LFunctions.EpsilonFactors.LambdaProduct
import Functoriality.SmallRank.LocalFields.WeilGroup.DecompositionGroupRepresentations
import Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ClassGroupChebotarev
import Functoriality.SmallRank.ClassFieldTheory.ArtinMap.HeckeCharacter
import Functoriality.SmallRank.ClassFieldTheory.ArtinMap.Completions
import Functoriality.SmallRank.ClassFieldTheory.ArtinMap.StandardAdditiveCharacter
import Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.HodgeTateCharacters
import Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.SplitPlaces
import Functoriality.SmallRank.ClassFieldTheory.ArtinMap.GlobalNorm
import Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.IdelicExistence
import Functoriality.SmallRank.ClassFieldTheory.ArtinMap.LocalNormCompatibility
section
open scoped Matrix Classical Kronecker
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilDeligneTheory
open SymmetricPowerDeduction in
def HodgeTateEquivalent (R : Rest) : Prop := ∀ (ι : PrimeWithPadicComplexIso) (K : TotallyRealSubfield) (r : MatrixGaloisRep ι K), ∃ ρ : Rep r.n (Ql ι.l),
  (∀ g : GG K, (ρ g).val = r.ρ g) ∧ (R.IsHT r ↔ PadicHodge.isHodgeTateAboveEll K.K ρ) ∧
    ∀ v, R.HT r v = PadicHodge.ht K.K ρ (ι.e.symm.toRingHom.comp v.embedding)
theorem HodgeTateEquivalent.ok {R : Rest} (h : HodgeTateEquivalent R) : HodgeTateCompatible R := fun ι K r =>
  let ⟨ρ, a, b, c⟩ := h ι K r; ⟨ρ, a, b.1, c⟩
open S SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData
variable {R : Rest} (hD : T.GaloisWeilDeligneProperties R) (hX : ∀ l [Fact l.Prime], PadicHodge.T.Trans l) (hL : ∀ l [Fact l.Prime], PadicHodge.T.HodgeTateDeRhamProperties l)
  (hR : HodgeTateEquivalent R)
include hD hX hL hR
end WeilDeligneTheory
end
end
section
open SymmetricPowerDeduction
namespace WeilDeligneTheory
theorem monodromy_and_kummer_and_steinberg : T.Weil ∧ T.BrauerNesbitt ∧ T.Dec ∧ T.Brauer ∧ T.ParFacts ∧ T.ClebschGordanParameter ∧ T.GrothendieckMonodromyTheorem ∧ T.TrGood ∧ T.Psi ∧ GaloisComparison.Kummer ∧
    (∀ m, 0 < m → T.SteinbergProperties m ∧ T.ChrFin m) ∧ (∀ m, T.Tame' m) ∧ ∀ m, AutomorphyLiftingStatement.IndLift m :=
  ⟨weil, bn, character_decomposition, brauer, P.parFacts, P.parTen, groth, trGood, psi', kummer, fun m h => ⟨spFacts m h, chrFin h⟩,
    tame', indLift⟩
theorem mainCFT (hc : CFT) : T.Rec ∧ T.Hecke := ⟨rec' hc weil, hecke' hc weil⟩
theorem numberTheoreticInputs_of_cft_chebotarev (hc : CFT) (h : Cheb) (ha : SolvableExtPrescribedCompletions) : GaloisComparison.NumberTheoryFacts :=
  nt h ha hc.gr (hecke' hc weil) (rec' hc weil) weil kummer
theorem mainEps (hc : CFT) (hD : DeligneEpsilonExistsUnique₂) (h5 : Del511) : T.Eps ∧ T.EpsLoc ∧ T.ParEps :=
  ⟨E.eps' hD (rec' hc weil) psi' trGood, E.epsLoc hD (rec' hc weil) psi' trGood h5, E.parEps hD psi'⟩
theorem mainLoc (hc : CFT) (hD : DeligneEpsilonExistsUnique₂) (h5 : Del511) (R : Rest) :
    LocalFacts (world R) ∧ AutomorphicComparison.LocalFactorShape (world R) ∧ ∀ x, (locOf x).Laws :=
  have h := (mainEps hc hD h5).2.1
  ⟨localFacts weil h R, localShape_world weil h R, fun x => laws_fin weil x h⟩
structure WeilDeligneInputs : Prop where
  lr : LocRec
  le : LocEx
  gr : GlobRec
  ge : GlobEx
  cheb : Cheb
  d41 : DeligneEpsilonExistsUnique₂
  deligneEpsilonTheorem : Del511
  la : LocAlg
theorem WeilDeligneInputs.classFieldTheory_of_inputs (h : WeilDeligneInputs) : CFT := classFieldTheory_of_rec_of_existence h.lr h.le h.gr h.ge
theorem localFacts_localShape_weilDeligne (h : WeilDeligneInputs) : CFT ∧ CharactersWithLocalConditions.Chebotarev ∧ SolvableExtPrescribedCompletions ∧ CMCharacterExistence ∧ GaloisComparison.NumberTheoryFacts ∧ T.Rec ∧ T.Hecke ∧ T.Eps ∧
    T.EpsLoc ∧ T.ParEps ∧ (∀ x, (locOf x).Laws) ∧
    ∀ R, LocalFacts (world R) ∧ AutomorphicComparison.LocalFactorShape (world R) ∧ T.GaloisWeilDeligneProperties R :=
  have c := h.classFieldTheory_of_inputs
  have e := mainEps c h.d41 h.deligneEpsilonTheorem
  ⟨c, chebotarev h.cheb, solvableExtPrescribedCompletions_of_cft_of_cheb c h.cheb, cmCharacterExistence_of_cft c, numberTheoreticInputs_of_cft_chebotarev c h.cheb (solvableExtPrescribedCompletions_of_cft_of_cheb c h.cheb), (mainCFT c).1, (mainCFT c).2,
    e.1, e.2.1, e.2.2, fun x => laws_fin weil x e.2.1,
    fun R => ⟨(mainLoc c h.d41 h.deligneEpsilonTheorem R).1, (mainLoc c h.d41 h.deligneEpsilonTheorem R).2.1, galoisWeilDeligneProperties_of_chebotarev (chebotarev h.cheb) R⟩⟩
end WeilDeligneTheory
end
