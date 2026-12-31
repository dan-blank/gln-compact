import Mathlib
import AnabelianGeometry.Foundations.ModuliSpaces.DefinableFamilies.RamifiedCharacter

noncomputable section

namespace PadicSections
namespace G
namespace FixedPointSeriesCongruence
open HR Function Classical LabelledCurveModuli B FrattiniFrame

def K0 : Prop := ∀ Φ : Fa, Φ.IsValidFamily → ∀ i (D : Set (HPlace Φ.k (Φ.X i).L)), D.Finite → Set.range (Φ.X i).S ⊆ D →
  ∃ rs : (Φ.X i).G →* towerGaloisGroup₂ Φ.k (Φ.X i).L (Φ.X i).A Φ.l D, Continuous rs ∧ Function.Surjective rs ∧
    (∀ σ t, ((rs σ t : twT Φ.k (Φ.X i).L (Φ.X i).A Φ.l D) : (Φ.X i).A) = σ (t : (Φ.X i).A)) ∧
    (∀ j, (frattiniSeries₂ _ Φ.l j).comap rs = LevelQuotientKernel (Φ.X i) Φ.l D j) ∧
    (∀ V ∈ D, rs '' (Φ.X i).Can (Φ.l ^ Φ.b) (Φ.ζ i) V = {si | ∃ W : towerPlace Φ.k (Φ.X i).L (Φ.X i).A Φ.l D,
      W.1.comap (algebraMap (Φ.X i).L _) = V.1 ∧ IsCanonicalGeneratorAtLevel Φ.l Φ.b (Φ.ζ i) W si}) ∧
    ∀ H : Subgroup (towerGaloisGroup₂ Φ.k (Φ.X i).L (Φ.X i).A Φ.l D), IsOpen (H : Set (towerGaloisGroup₂ Φ.k (Φ.X i).L (Φ.X i).A Φ.l D)) → ∀ a : (Φ.X i).A,
      a ∈ SeparableFixedField₂ (Φ.X i) (H.comap rs) ↔ ∃ t ∈ IntermediateField.fixedField H, (t : (Φ.X i).A) = a
end FixedPointSeriesCongruence
end G
end PadicSections
