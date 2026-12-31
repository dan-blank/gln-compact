import ArtinConjecture.AllFields.EveryField.Operators.BlockPoles.Defs
import ArtinConjecture.AllFields.EveryField.PatchedComplexes.InducedModules
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.BlockConjugationInduction
open CategoryTheory ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinAllFields.EF.Sh

section
variable {N M : ℕ} {K : Type} [Field K] [NumberField K]

variable (p : ℕ) [Fact p.Prime] (B : Blk N M K)

def vars : Finset (Pl K × Fin N) :=
  ((finite_wild p K).toFinset ×ˢ Finset.univ).filter fun x => ¬ B.Has x.1 x.2

noncomputable instance : LinearOrder (vars p B) := LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective

variable {p}

variable (X : Side p K)

end

variable {p N M : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R]
  (X : Side p K) (δ : Fin N → (Af K)ˣ →* Rˣ) (B : Blk N M K) (J : Subgroup (GA K M))

variable (W : Rep.{0} R J)

end ArtinAllFieldsProofs.BlockConjugationInduction
