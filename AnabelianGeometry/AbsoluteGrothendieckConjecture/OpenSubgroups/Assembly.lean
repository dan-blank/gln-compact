import AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.IntermediateStatements

namespace AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Top
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem schreierFreeProP_of_freeIndexP_assembly (hCH : OpenSubgroupIndexPInduction p) (hFS : FreeStep_Cut p) : SchreierFreeProP p := by
  intro F _ _ _ _ _ _ hP hPicZeroTorsionFree V hV
  exact hCH F hP (fun U => IsFreeProP p U) hPicZeroTorsionFree (fun U U' hU hPr hI => hFS F U U' hU hI hPr) V hV

theorem schreierSurfaceProP_of_surface_step (hCH : OpenSubgroupIndexPInduction p) (hSS : SurfStep_Cut p) : SchreierSurfaceProP p := by
  intro F _ _ _ _ _ _ hP hS V hV
  refine hCH F hP (fun U => Surf p U) hS ?_ V hV
  rintro U U' hU ⟨g, a, b, hab⟩ hI
  obtain ⟨g', a', b', h', -⟩ := hSS F U U' g a b hU hI hab
  exact ⟨g', a', b', h'⟩

end
end AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Top
