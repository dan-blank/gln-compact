import GaussianModel.FormsAsCovers.ShearedStability.GoodSheaves.AdditiveBounds
import GaussianModel.FormsAsCovers.ShearedStability.GoodSheaves.SectionSpan
import GaussianModel.FormsAsCovers.ShearedStability.MapToLine

noncomputable section
namespace FormsAsCovers.Shear
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing RamanujanBound.Descent RamanujanBound.Axes

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} (R : Type) [Ring R] [BigLength R] (L : 𝔸.Line)

theorem isCentral_sec (x : Subring.center B) (g : G) : IsCentral (tw 𝔸 R g) (sec x g) where
  comm f := natural_sec x g f
  map E := ObjectProperty.hom_ext _ <| (cancel_mono ((𝔸.twistAdd R g g _ rfl).hom.app E.obj)).1 <|
    (𝔸.twist_map_toTwist R x E.obj rfl).trans (𝔸.toTwist_twist R x E.obj rfl).symm
  shift E := by
    let i := (isFin (𝔸.Large R)).ι.commShiftIso (1 : ℤ)
    refine ⟨ObjectProperty.homMk (i.hom.app ((tw 𝔸 R g).obj E) ≫ ((𝔸.twist R g).commShiftIso (1 : ℤ)).inv.app E.obj ≫ (𝔸.twist R g).map (i.inv.app E)),
      ObjectProperty.hom_ext _ ((i.hom.naturality_assoc (sec x g E) _).trans ?_)⟩
    exact (i.hom.app E ≫= ((Category.assoc ..).symm.trans (((Large.times_shift (E := E.obj) (x := x) (g := g) 1).symm =≫ _).trans
      (times_comm x g (i.inv.app E)).symm))).trans (i.hom_inv_id_app_assoc E _)

end FormsAsCovers.Shear
