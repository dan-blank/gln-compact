import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.InertiaKummerStatement

namespace AbsoluteGrothendieck.PuncturedLineInertia.ProPGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F]

theorem lc_top {P : Type} [Group P] (t : (⊤ : Subgroup F) →* P) (ht : IsLocallyConstant t) :
    IsLocallyConstant (t.comp (Subgroup.topEquiv.symm.toMonoidHom) : F → P) :=
  (show IsLocallyConstant (fun y : F => t ⟨y, Subgroup.mem_top y⟩) from
    ht.comp_continuous (continuous_id.subtype_mk _))

theorem map_prod_ofFn {G P : Type} [Monoid G] [Monoid P] (T : G →* P) {n : ℕ} (x : Fin n → G) :
    T (List.ofFn x).prod = (List.ofFn fun i => T (x i)).prod := by
  rw [map_list_prod, List.map_ofFn]
  rfl

variable [IsTopologicalGroup F]

end

end AbsoluteGrothendieck.PuncturedLineInertia.ProPGroups
