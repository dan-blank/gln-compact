import ArtinConjecture.GaloisFields.Statements.FamilyAssembly.FirstComposition
set_option autoImplicit false
noncomputable section
open ArtinGalois.Fam

theorem ArtinGalois.Fam.FamilyFirstComposition.xFrob_holds : ArtinGalois.Fam.FamilyFirstComposition.GaloisSideFrobeniusConclusion := by
  unfold ArtinGalois.Fam.FamilyFirstComposition.GaloisSideFrobeniusConclusion
  intro hFamilyThroughAnchor hFrob _ up ins o s
  exact ⟨hFamilyThroughAnchor up ins o s, hFrob up ins o s (hFamilyThroughAnchor up ins o s)⟩
