import Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.Defs
import Functoriality.SmallRank.AutomorphicForms.Definitions.AttachedGaloisRepresentations
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
noncomputable section
namespace AutomorphyLifting.TrivialMonodromyCompatibility
variable {m : ℕ}
def NoN {x : Pt} (φ : Par x) : Prop := ∀ e ∈ φ, e.1.2 = 0
def IsAttachedSemisimple (π : AutomorphicRepresentationsGL.FC m) (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (r : Rep m (Ol l)) : Prop :=
  AutomorphyLifting.E.IsAttachedHalfExponent π.π ι (AutomorphyLifting.E.hf m) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal π.k) (gen r)
end AutomorphyLifting.TrivialMonodromyCompatibility
