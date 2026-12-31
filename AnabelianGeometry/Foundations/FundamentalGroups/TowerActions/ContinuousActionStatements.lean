import AnabelianGeometry.Foundations.Statements.OrbifoldLevels.InductiveStep

namespace PadicSections
namespace G
namespace PuncturedLineSections

open B HR AffineCurveCorrespondences

noncomputable section

def Sa {K : Type} [Field K] (l : ℕ) {n : ℕ} (a : Fin n → Option (HE.Cl K)) (s : HE.GK K →* RingAut (MarkedLineTower l a)) : Prop :=
  (∀ y : MarkedLineTower l a, IsOpen {g : HE.GK K | s g y = y}) ∧ ∀ (g : HE.GK K) (x : HE.Cl K), s g (cM l a x) = cM l a (g x)
end

end PuncturedLineSections
end G
end PadicSections
