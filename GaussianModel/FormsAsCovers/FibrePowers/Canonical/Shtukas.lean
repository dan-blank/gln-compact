import GaussianModel.FormsAsCovers.FibrePowers.Canonical.Points
import GaussianModel.FormsAsCovers.FibrePowers.Canonical.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Powers.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass Grand Filter Topology
open Grand.Far Grand.𝔸 Matrix Points Shtuka Joint
open GaussianFoundations.Integers (constants)
open RamanujanBound.Cusp (GA global)
open FormsAsCovers.Graph (base)
open Grand.Count

variable {L : Lin} [World L] [Arith L] {n u : ℕ} [HasField n] [NeZero n] {ι : Type} [Finite ι] {p : Dense L n} {G : Ground L n}

section
variable (P : G.Power u)

abbrev coreField : SubField P.top.F := generated P.emb (P.copy · |>.emb)

theorem coreField_le (t : ℝ) : coreField P ≤ (coreField P).preimage (P.top.φ.emb t) :=
  sup_le ((SitedFieldEmbedding.range_le _).2 fun _ _ X => SubField.sup_left ((SitedFieldEmbedding.range_apply _).2 ⟨_, P.flow X t⟩))
    (iSup_le fun j => (SitedFieldEmbedding.range_le _).2 fun _ _ X => SubField.sup_right (SubField.mem_iSup j ((SitedFieldEmbedding.range_apply _).2 ⟨_, (P.copy j).flow X t⟩)))

def coreFlow (t : ℝ) : SitedFieldEmbedding (coreField P).lin (coreField P).lin :=
  ((P.top.φ.emb t).comp (coreField P).incl).codRestrict _ fun _ _ X => coreField_le P t (SubField.incl_mem _ X)

@[simp] theorem incl_coreFlow (t) (X : Lin.Sub _ ι) : (coreField P).incl (coreFlow P t X) = P.top.φ.emb t ((coreField P).incl X) := SitedFieldEmbedding.incl_codRestrict ..

end

end FormsAsCovers.Powers.Canonical
