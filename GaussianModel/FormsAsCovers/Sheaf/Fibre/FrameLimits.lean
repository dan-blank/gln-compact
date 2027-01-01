import GaussianModel.FormsAsCovers.Sheaf.Fibre.UltraproductGenerators
import GaussianModel.FormsAsCovers.Sheaf.Fibre.UniversalFormulas
import GaussianModel.FormsAsCovers.GenericFibre.RationalHeart.DenseFunctorLimits

noncomputable section

namespace FormsAsCovers.Sheaf.Fibre

open CategoryTheory Limits RamanujanBound Filter Topology Values
open Formula (lift liftIso)
open NullSerreQuotient (Q)

variable {P C : Type*} [Category P] [Preadditive P] [HasFiniteBiproducts P] [Category C] [Abelian C] [Length C] {L : Line P} {W : P ⥤ C} [W.Additive]
  (B : Band L W) (O : Pole L W) {θ ε : ℝ}

section
variable {B} {I : Type*} {𝒰 : Ultrafilter I} {X X' : BddFamily 𝒰 fun _ => Formulas B.T}

abbrev Atlas.termsHom (t : X ⟶ X') : B.terms X ⟶ B.terms X' := BddFamily.homMk fun i => (lift B.T).map (t.hom i)

theorem Atlas.eval_map (t : X ⟶ X') : (Q _).map (termsHom t) = (B.eval 𝒰).map ((Q _).map t) := rfl

end

abbrev Frame.gen {O : Pole L W} {G : C} {b : L.S → (G ⟶ G)} (F : Frame O b) : Gen (lift O.O) G := ⟨_, F.A, F.u, O.ρ F.A⟩

variable (thick : L.Thick W)
include thick

end FormsAsCovers.Sheaf.Fibre
