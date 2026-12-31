import AnabelianGeometry.Foundations.MagnusExpansion.AutomorphismAction

namespace PadicSections
namespace MagnusFiltration

open SurfaceWeightFiltration SurfaceWordRingMaps SurfaceMagnusMaps LetterRaisingWeights

namespace CharacteristicSteps

variable (p : ℕ) [Fact p.Prime] {g w : ℕ} (hw : 1 ≤ w) {F : Type} [Group F]
  [TopologicalSpace F] (x : SL g → F) (hF : IsPresented p F x {surfaceWord g}) (n : ℕ)
  (φ : F →* (SurfaceWordRing p g w n)ˣ) (hφ : Good p g w x n φ) (α : MulAut F)

noncomputable def cc (i : SL g) : SurfaceWordRing p g w n :=
  ((φ (α (x i)) : (SurfaceWordRing p g w n)ˣ) : SurfaceWordRing p g w n) - 1

end CharacteristicSteps

end MagnusFiltration
end PadicSections
