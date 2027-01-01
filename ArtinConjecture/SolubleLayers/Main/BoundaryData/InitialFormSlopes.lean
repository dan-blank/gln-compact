import ArtinConjecture.SolubleLayers.FittingIdeals.GroundFields.ConstructionFromData
import ArtinConjecture.SolubleLayers.ZetaCocycles.PlacesAboveP
import ArtinConjecture.SolubleLayers.BoundaryPoints.Setting
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Levels.WideLevels
import ArtinConjecture.SolubleLayers.PadicPeriods.Slope
import ArtinConjecture.SolubleLayers.PadicPeriods.Embeddings
noncomputable section
namespace ArtinSoluble.Main.BoundaryDataConstruction
open R.Construct P.Slope
open PadicHodge (Γ Qp)
open FrobeniusInertiaGalois₂ (Fld Gal mem_Gal Gal_anti isOpen_Gal)
open ArtinGalois.Data (I1 I2 I3 I4 I5 I6 I7 I8 I9 AuxiliaryFieldDatum LieOverSamePlace)
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7} {d9 : I9 d8} {d10 : AuxiliaryFieldDatum d9} {S : R.Setting p} {Bz : Z.Base p} {g : GQ} {s : Γ p}

theorem res_eq (g s) : DworkFamily.St.res (Bz.emb g) s = Bz.loc g s := (congrFun (Bz.loc_eq_res g) s).symm
theorem loc_dec (Bz : Z.Base p) (g s) : Bz.loc g s ∈ DworkFamily.St.DecompositionGroupAt (Bz.inducedPlace g).ideal :=
  (Bz.inducedPlace g).D_eq.le ((Bz.mem_D_inducedPlace g).2 ⟨s, rfl⟩)
theorem mem_locR_iff_loc_mem_galois {k : Fld} : s ∈ DworkFamily.St.localGaloisSubgroup (Bz.emb g) k (Bz.inducedPlace g).ideal ↔ Bz.loc g s ∈ Gal k := by
  rw [DworkFamily.St.localGaloisSubgroup, Subgroup.mem_comap, res_eq]; exact and_iff_right (loc_dec ..)
end ArtinSoluble.Main.BoundaryDataConstruction
