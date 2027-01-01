import Mathlib
import ArtinConjecture.GaloisFields.Statements.GlobalData.DataProperties
import ArtinConjecture.GaloisFields.Statements.Deformations.IntermediateStatements
import ArtinConjecture.GaloisFields.Statements.GlobalData.HassePrinciple
import ArtinConjecture.SolubleLayers.Main.Defs
import ArtinConjecture.GaloisFields.Statements.GlobalData.Basic
import ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.ClassicalDuality
import ArtinConjecture.GaloisFields.Statements.Rigidity.EulerCharacteristic

set_option autoImplicit false

open ArtinGalois.BNodes30 in
theorem ArtinGaloisProofs.RigidityModEta.rigUp_holds : ArtinGaloisProofs.RigidityModEta.RigUp := by
  unfold ArtinGaloisProofs.RigidityModEta.RigUp
  exact fun hC hB C h1 h2 h3 h4 h5 h6 h7 => hB C (hC C ⟨h1, h2, h3, h4, h5, h6⟩ h7)
