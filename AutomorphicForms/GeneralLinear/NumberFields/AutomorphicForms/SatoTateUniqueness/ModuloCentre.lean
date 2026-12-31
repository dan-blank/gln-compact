import AutomorphicForms.GeneralLinear.NumberFields.Statements.LanglandsGroup.UniquenessStatement
import AutomorphicForms.GeneralLinear.NumberFields.Statements.SatoTate.Statement
import AutomorphicForms.GeneralLinear.NumberFields.Statements.LanglandsGroup.Uniqueness
import AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Topology RamanujanSelberg Matrix Function
open GeneralLinearForms.Unique (Cpt Wreath Generic)

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Unique3.ModelsModuloCentre
open Shape LanglandsGroupUniqueness

theorem wreath {Γ : Cpt} (h : Wreath Γ) (U : Subgroup Γ) (o : IsOpen (U : Set Γ)) : Wreath U := by
  intro V B m hV hB l hm
  have oB : IsOpen (B.map U.subtype : Set Γ) := o.isOpenMap_subtype_val _ hB.2
  have := (B.map U.subtype).quotient_finite_of_isOpen oB
  have := (B.map U.subtype).finiteIndex_of_finite_quotient
  let N := (B.map U.subtype).normalCore
  have oN : IsOpen (N : Set Γ) := Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _ (Subgroup.isClosed_of_isOpen _ oB))
  obtain ⟨c, h1, h2, h3⟩ := h N N m ⟨inferInstance, oN⟩ ⟨inferInstance, oN⟩ le_rfl hm
  let f : U →* Γ ⧸ N := (QuotientGroup.mk' N).comp U.subtype
  have := Fintype.ofFinite f.range
  have mem {x : U} (k : x.1 ∈ N) : x ∈ B := (Subgroup.mem_map_iff_mem U.subtype_injective).1 (Subgroup.normalCore_le _ k)
  refine Unique.KummerP.push f.rangeRestrict f.rangeRestrict_surjective V B (fun x k => l (mem ((QuotientGroup.eq_one_iff _).1 (congrArg Subtype.val k))))
    (fun u δ => c u δ) ((h1.comp_continuous continuous_subtype_val).comp fun a (δ : f.range) => a δ) (fun σ τ x => (h2 σ τ x).trans ?_) fun w => ?_
  · obtain ⟨_, y, rfl⟩ := x
    rfl
  · obtain ⟨b, k, e⟩ := h3 (Function.extend Subtype.val w 0)
    obtain ⟨b, k', rfl⟩ := Subgroup.normalCore_le _ k
    exact ⟨b, k', funext fun δ => (congrFun e δ).trans (Subtype.val_injective.extend_apply _ _ _)⟩
end GeneralLinearForms.MainStatements₂.Unique3.ModelsModuloCentre
