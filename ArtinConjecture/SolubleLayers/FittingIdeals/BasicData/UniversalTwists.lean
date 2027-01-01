import ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Defs
import ArtinConjecture.SolubleLayers.SelmerGroups.Representations.MatrixRepresentation
import ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main
import ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main

noncomputable section
namespace ArtinSoluble

def MatRep.twistBy {G T ι A : Type} [Group G] [TopologicalSpace G] [CommGroup T] [TopologicalSpace T] [Fintype ι]
    [DecidableEq ι] [CommRing A] (ρ : MatRep G ι A) (γ : G →ₜ* T) : MatRep G ι (Iwasawa A T) :=
  (ρ.base (Iwasawa A T)).twist ((Iwasawa.univChar A T).comp γ.toMonoidHom)

theorem MatRep.twistBy_apply {G T ι A : Type} [Group G] [TopologicalSpace G] [CommGroup T] [TopologicalSpace T] [Fintype ι]
    [DecidableEq ι] [CommRing A] (ρ : MatRep G ι A) (γ : G →ₜ* T) (g : G) (i j : ι) :
    ρ.twistBy γ g i j = Iwasawa.of A (γ g) * algebraMap A _ (ρ g i j) := rfl

end ArtinSoluble
