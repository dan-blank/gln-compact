import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTateUniqueness.Statement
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

variable {L L' : Langlands} (s : Splitting L) (s' : Splitting L') {K : Type} [Field K] [NumberField K] (ε : K →+* Qbar)

theorem mem_fix {σ} : σ ∈ Fix ε ↔ ∀ a, σ (ε a) = ε a := by simp [Subgroup.mem_iInf]
theorem open_fix : IsOpen (Fix ε : Set (Qbar ≃ₐ[ℚ] Qbar)) := by
  let b := Module.finBasis ℚ K
  have : (Fix ε : Set (Qbar ≃ₐ[ℚ] Qbar)) = ⋂ i, (MulAction.stabilizer (Qbar ≃ₐ[ℚ] Qbar) (ε (b i))) := Set.ext fun z => by
    rw [Set.mem_iInter]
    refine (mem_fix ε).trans ⟨fun h i => h _, fun h a => ?_⟩
    exact LinearMap.congr_fun (b.ext (f₁ := ((z : Qbar →+* Qbar).comp ε).toRatAlgHom.toLinearMap) (f₂ := ε.toRatAlgHom.toLinearMap) h) a
  rw [this]
  exact isOpen_iInter_of_finite fun i => stabilizer_isOpen_of_isIntegral (K := ℚ) _

abbrev GaloisGroupOfField : Cpt := Cpt.sub ⟨GaussianFoundations.Motives.GalQ⟩ (Fix ε) (Subgroup.isClosed_of_isOpen _ (open_fix ε))
instance : TotallyDisconnectedSpace (GaloisGroupOfField ε) := have := LanglandsGroupUniqueness.generic.td; Subtype.totallyDisconnectedSpace
end GeneralLinearForms.MainStatements₂.Unique3.ModelsModuloCentre
