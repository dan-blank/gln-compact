import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.LeafBundle.Bundle

namespace AbsoluteGrothendieck.SenModuleBundle.SenLeafBundle₂

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

theorem senModule_leafTheorem_of_bundle (hB : senModuleBundleExists) : senModuleLeafTheorem := by
  intro p _ Cp _ _ _ _ _ G _ _ _ _ S hW hD hT L Y hTB D
  obtain ⟨C, C', -, -, -, N, hN⟩ := hB p Cp G S hW L Y D
  exact ⟨C, C', N, hN, AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafTheorem.top_LB p Cp G S hW hD hT L Y hTB N⟩

end AbsoluteGrothendieck.SenModuleBundle.SenLeafBundle₂
