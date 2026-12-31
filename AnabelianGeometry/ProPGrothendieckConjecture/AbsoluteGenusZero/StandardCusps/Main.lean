import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CuspSteps

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative ProPGrothendieck.CuspidalExtension Function
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {r : ℕ} {P : Type} [Group P] [TopologicalSpace P]
def standardCusp (S : CuspidalExtension.ProPSurfaceGroup p 0 r P) (i : Fin r) : Cusp₂ S := ⟨fun t => S.c i (ofAdd t), i, 1, fun t => by simp⟩
end
end ProPGrothendieck.AbsoluteGenusZero
