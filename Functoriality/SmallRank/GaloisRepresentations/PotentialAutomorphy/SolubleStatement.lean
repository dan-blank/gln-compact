import Functoriality.SmallRank.AutomorphicForms.Definitions.HypothesisBundles
import Functoriality.SmallRank.GaloisRepresentations.Automorphy.Recognition
import Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement
import Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.CentralCharacter
open NumberField
noncomputable section
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
def CyclicBaseChangeOfSelfTwist : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] (d : ℕ) s σ η, CycExt k k' d s σ η → d.Prime →
  ∀ (n : ℕ) (π : Cusp k (Fin n)), 0 < n → π.Unitary → π.tw η = π → ∃ (m : ℕ) (π' : Cusp k' (Fin m)), n = m * d ∧
    π'.Unitary ∧ π'.cj σ ≠ π' ∧ IsWeakLifting π fun j : Fin d => π'.cj (σ ^ j.val : k' ≃+* k').symm
structure SolubleAutomorphy : Prop where
  K : GaloisRepresentationFacts
  B : Bas
  W : WeilGroupTheorems
  G : GlobalGLTheorems
  p : PolarizedGaloisRepExistence
  art : T.ArtinFiniteOrderGaloisToHeckeCharacter
  cyc : T.CycOf
  cft : WeilDeligneTheory.CFT
  alg : WeilDeligneTheory.LocAlg
  aw : CyclicBaseChangeWeak
  a51 : WeakLiftingIsStrong
  ab : CyclicBaseChangeOfSelfTwist
end AutomorphicRepresentationsGL
