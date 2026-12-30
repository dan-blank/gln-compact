import AbelianVarieties.MumfordTate.ThetaModels.PointTateTensors
import AbelianVarieties.MumfordTate.ThetaModels.SpecialPointGaloisLaw
import AbelianVarieties.MumfordTate.ThetaModels.SpecialPointInertia
import AbelianVarieties.MumfordTate.ThetaModels.MumfordTateStatement
import AbelianVarieties.MumfordTate.TateForms.Motives.TateHodgeTensors.TateIffHodge
import AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.ComplexMultiplication.TateIffHodge
import AbelianVarieties.MumfordTate.ThetaModels.SpecialPointHodgeTensors
import AbelianVarieties.MumfordTate.ThetaModels.PeriodLatticeSpan
import AbelianVarieties.MumfordTate.ThetaModels.TorsionConjugationLaw

open Complex Matrix

namespace MumfordTateTateForms

variable {g : ℕ}

theorem special_pt {J : Type} [Fintype J] [DecidableEq J] (hg : 0 < g) {k : Mat ℝ (g + g)}
    (hk : IsSymplecticMatrix k) (h : Special k) : ∃ (P : Pt g) (p : ℕ), P.k = k ∧ p.Prime ∧
      ∀ (j : ℕ) (w : Ten ℤ J (g + g)), TateAt P.X p j w ↔ IsHodgeTensor (FrameComplexStructure₅ k) j w :=
  special_pt' hg hk h

end MumfordTateTateForms
