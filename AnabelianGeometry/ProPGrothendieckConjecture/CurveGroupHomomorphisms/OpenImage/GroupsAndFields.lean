import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Defs
import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.EquivariantEmbeddingUniqueness
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.FieldsBelowCurve
import AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.TowerGaloisTheory
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.SecondHomologyWeight.AutomorphismActionOnForm

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField CurvesBelowTowersStatements
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)

theorem isProPSurfaceGroup_surfaceSystem_top {p : ℕ} {Q : Type} [Group Q] [TopologicalSpace Q] {g : ℕ} {a b : Fin g → Q} (h : IsProPSurfaceGroup p a b) :
    SurfSys p ⊤ g (tp a) (tp b) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, Subtype.ext ?_, fun P _ _ hP α β hr => ?_⟩
  · rw [← Subgroup.coe_subtype, map_list_prod, List.map_ofFn]
    exact h2
  · obtain ⟨t, ⟨t1, t2, t3⟩, ht⟩ := h3 P hP α β hr
    refine ⟨t.comp (⊤ : Subgroup Q).subtype, ⟨t1.comp_continuous continuous_subtype_val, congrFun t2, congrFun t3⟩,
      fun u ⟨u1, u2, u3⟩ => ?_⟩
    rw [← ht (u.comp ((MonoidHom.id Q).codRestrict ⊤ fun _ => trivial))
      ⟨u1.comp_continuous (continuous_id.subtype_mk fun _ => trivial), funext u2, funext u3⟩]
    rfl

end ProPGrothendieck
