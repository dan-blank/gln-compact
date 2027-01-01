import ArtinConjecture.SolubleLayers.ZetaCocycles.Twists
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.CyclicExtensions.Global

noncomputable section
namespace ArtinSoluble.Z.PartialLFunctionIdentity
open Polynomial Function C.Zeta.CyclicExtensions

variable {G G₁ : Subgroup GQ} {π π₁ : Form} {S : Set QPlace} {a : GQ} {M : Type} [CommMonoid M]

theorem wt_out (g : GQ) : π.wt (g : GQ ⧸ π.G).out = π.wt g := (QuotientGroup.mk_out_eq_mul π.G g).elim fun a e => e ▸ wt_mul g a.2

end ArtinSoluble.Z.PartialLFunctionIdentity
