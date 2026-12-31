import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.StandardCover.ProductGroup
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.ProductDisc
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.MultilinearForms
import ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.FractionsExponential
noncomputable section
open Matrix NumberField Filter Topology Function
namespace ArtinSoluble.Z.K.ResidueDiscCover.StandardCover
open C.Rec (Disc M Emb Pole)
open scoped C.Rec.Symb
set_option linter.unusedSectionVars false
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {n J : Type} [Fintype n] [Fintype J]
  (X : CMTypeData k p) {z : P.Roots p}
open ProductGroupLogarithms C.Rec.Disc

namespace Legs
section
variable (𝔏 : Legs k ι J) (t : ∀ j, (𝔏.l j).LocalFactorType z) (n)
def v : 𝔏.G := fun j => (t j).v
@[simp] theorem pr_v_eq_component_v (j) : 𝔏.pr j (𝔏.v t) = (t j).v := rfl
end
variable (𝔏 : Legs k X.ι J) (t : ∀ j, (𝔏.l j).LocalFactorType z)

structure Ok : Prop where
  conn : 𝔏.Q = X.conn
  componentCompatible : ∀ j, (t j).Fits X.Φ
  roots : IsRoots k X.ι z

end Legs

end ArtinSoluble.Z.K.ResidueDiscCover.StandardCover
