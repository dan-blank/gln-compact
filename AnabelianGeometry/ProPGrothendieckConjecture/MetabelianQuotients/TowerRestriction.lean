import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Defs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.NoNode.HyperplaneCocycleStatement
import AnabelianGeometry.ProPGrothendieckConjecture.Main
import AnabelianGeometry.ProPGrothendieckConjecture.DifferentialForms.Main

noncomputable section
namespace ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField
open AbsoluteGrothendieck.L0 (Qb chi)

section
variable {k G : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

def towerRestrict (T : BranchedGaloisCover k G) (V : Subgroup G) (hV : IsOpen (V : Set G)) : BranchedGaloisCover k V where
  KK := T.KK
  af := T.af.comp V.subtype
  lin := ⟨fun f c => T.lin.1 f c, fun z => (T.lin.2 z).preimage continuous_subtype_val⟩
  inj := T.inj.comp Subtype.val_injective
  curveCondition := by
    rw [fx_comp_subtype_top]
    exact ((ga_holds₂ k G T).2.1 V hV).1
  ram := quo_ram (T := T) (q := MonoidHom.id V) (bf := T.af.comp V.subtype) (i := AlgHom.id k T.KK) Function.surjective_id
    (fun _ _ => rfl) (fun y => ⟨fun _ v hv => by rw [show v = 1 from hv]; simp, fun _ => ⟨y, rfl⟩⟩) hV continuous_id

variable {V : Subgroup G} (hV : IsOpen (V : Set G))

end

end ProPGrothendieck.MetabelianQuotients
