import GaussianModel.FormsAsCovers.FibrePowers.Points.Main
import GaussianModel.FormsAsCovers.FibrePowers.TotalSpace.Main
import GaussianModel.FormsAsCovers.FibrePowers.FunctionFields.Bounded
import GaussianModel.FormsAsCovers.FibrePowers.FunctionFields.Countable
import GaussianModel.FormsAsCovers.FibrePowers.FunctionFields.Ratio

noncomputable section
namespace FormsAsCovers.Powers.Points
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Far Filter Topology
open Shtuka Grand.Count
open GaussianFoundations.Laurent (Op OpHom)
open Grand.Variety (late Consts)
open FormsAsCovers.Graph (base)

variable {L : Lin} [World L] [Arith L] {n u : ℕ} [HasField n] {J : Type} {𝓕 : J → Factor}

namespace Ground
variable {G : Ground L n} (Q : ∀ j, G.Part (𝓕 j))

def Generated : Prop := ∃ S : ∀ j, Set (Op (𝓕 j).F), (∀ j, (S j).Countable) ∧ Generates (Op G.consts.lin) (⋃ j, OpHom.ofFEmb ((compositum Q).emb j) '' S j)

variable {Q} [Fintype J] [DecidableEq J]

theorem Generated.bounded (h : Generated Q) (X : Sys G.F) (x : X.Over G.consts ⊤) : (compositum Q).smallness.Bounded late fun _ => X :=
  have ⟨_, c, gen⟩ := h
  Generates.bounded _ gen (Set.countable_iUnion fun j => (c j).image _) (fun _ m => (Set.mem_iUnion.1 m).imp fun _ => .imp fun _ => And.right) x

namespace Power
variable [NeZero n] {𝓖 : Setting L n} (sees : 𝓖.SeesLegs) (P : G.Power u)

instance : Consts (Op P.top.consts.lin) (Op P.emb.range.lin) := ⟨.ofFEmb (SubField.inclusion P.consts_le)⟩

theorem tower (a) : Variety.emb (Op P.emb.range.lin) (Op P.top.F) (Variety.emb (Op P.top.consts.lin) _ a) = Variety.emb _ _ a :=
  Op.graph_inj.1 <| show (OpHom.ofFEmb P.emb.range.incl (OpHom.ofFEmb (SubField.inclusion P.consts_le) a)).graph = (OpHom.ofFEmb P.top.consts.incl a).graph by simp

end Power
end Ground

end FormsAsCovers.Powers.Points
