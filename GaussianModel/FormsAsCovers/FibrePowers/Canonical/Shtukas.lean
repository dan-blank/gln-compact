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

variable {P} in
theorem core_ext {X Y : (coreField P).lin.Sub ι} (e : (coreField P).incl X = (coreField P).incl Y) : X = Y := (coreField P).incl.isometry.injective e

abbrev coreGround : Ground L n where
  F := (coreField P).lin
  const := (genBase ..).comp G.const
  φ.emb := coreFlow P
  φ.emb_one X := core_ext (by rw [incl_coreFlow, Scaling.emb_one])
  φ.emb_mul p q X := core_ext (by simp only [incl_coreFlow, Scaling.emb_mul _ p q])
  φ.emb_const := by
    rintro _ _ t _ ⟨C, -, rfl⟩
    exact core_ext (by rw [incl_coreFlow, SitedFieldEmbedding.comp_apply, incl_genBase, ← P.flow, G.φ.emb_const _ (SitedFieldEmbedding.range_self ..)])
  into := have ⟨_, σ, e⟩ := P.top.into; ⟨_, σ.comp (coreField P).incl, fun C => by simp only [SitedFieldEmbedding.comp_apply, incl_genBase, P.const, e]⟩
  one := (genBase ..).comp G.one
  one_const _ := by simp only [SitedFieldEmbedding.comp_apply, G.one_const]
  one_flow X t := core_ext (by simp only [SitedFieldEmbedding.comp_apply, incl_coreFlow, incl_genBase, G.one_flow, P.flow])

abbrev core : G.Power u where
  top := coreGround P
  emb := genBase ..
  const _ := rfl
  flow X t := core_ext (by simp only [incl_coreFlow, incl_genBase, P.flow])
  one _ := rfl
  points := have ⟨_, σ, e⟩ := P.points; ⟨_, σ.comp (coreField P).incl, fun C => by simp only [SitedFieldEmbedding.comp_apply, incl_genBase, e]⟩
  copy j := ⟨genCopy _ _ j, fun C => core_ext (by simp only [SitedFieldEmbedding.comp_apply, incl_genBase, incl_genCopy, P.const, (P.copy j).const]),
    fun X t => core_ext (by simp only [incl_coreFlow, incl_genCopy, (P.copy j).flow]), fun z => by
      constructor <;> exact core_ext (by simp only [SitedFieldEmbedding.comp_apply, incl_genBase, incl_genCopy, P.one, (P.copy j).legs z])⟩

end

end FormsAsCovers.Powers.Canonical
