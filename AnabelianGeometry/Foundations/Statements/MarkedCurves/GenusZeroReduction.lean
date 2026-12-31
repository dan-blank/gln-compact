import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero
import AnabelianGeometry.Foundations.Statements.MarkedCurves.GroupRingFunctions
import AnabelianGeometry.Foundations.Assembly.WeakChebotarevDischarged.Main
import AnabelianGeometry.Foundations.Statements.MarkedCurves.WeilSchmidt
import AnabelianGeometry.Foundations.Statements.MarkedCurves.UnitRootPart
import AnabelianGeometry.Foundations.RepresentationTheory.GreenLifting.Statements
import AnabelianGeometry.Foundations.Assembly.Reconstruction.Main
import AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.Main

noncomputable section

namespace PadicSections
namespace G
namespace HR

section Seams

variable (p l n : ℕ) {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] (π : E →* HE.GK K) (c : Fin n → π.ker) (PL : Set (ValuationSubring (HE.Cl K)))

def frattiniSeries (F : Subgroup E) : ℕ → Subgroup E
  | 0 => F
  | m + 1 => (Subgroup.closure ({y | ∃ x ∈ frattiniSeries F m, y = x ^ l} ∪
      {y | ∃ x ∈ frattiniSeries F m, ∃ z ∈ frattiniSeries F m, y = x * z * x⁻¹ * z⁻¹})).topologicalClosure

def aStar {D : HE.Datum K} (t : Fin n → Option D.Om) : Fin n → Option (AlgebraicClosure D.Om) :=
  fun i => Option.map (algebraMap D.Om (AlgebraicClosure D.Om)) (t i)

def Link (D : HE.Datum K) : Prop :=
  ∃ (aU : ValuationSubring (HE.Cl K) → Fin n → Option (kF (K := K) p)) (t : Fin n → Option D.Om) (i0 : ℕ),
  (∀ u ∈ PL, ∃ d : ℕ, HE.DegIs p u d ∧ PtNorm (aU u) ∧
    (∀ i, Option.map (fun x => x ^ (p ^ d)) (aU u i) = aU u i) ∧
    ∃ al : MarkedLineGaloisGroup l (aU u) ≃ₜ* π.ker, Mark π.ker c l (aU u) al ∧
    ∃ ph : MarkedLineTower l (aU u) ≃+* MarkedLineTower l (aU u), FixesLineCoordinate l (aU u) ph ∧ ActsAsPowOnConstants l (aU u) (p ^ d) ph ∧
    ∃ e : E, HE.Fr p (π e) u d ∧ Rel π.ker l (aU u) ph al e) ∧
  PtNorm t ∧ (∀ (g : HE.GK K) i, Option.map (fun x => g • x) (t i) = t i) ∧
  (∀ i, (∀ x ∈ t i, x ∈ D.R i0) ∧
    HE.AA D fun u => Option.map (D.ev i0 u) (t i) = Option.map Subtype.val (aU u i)) ∧
  (∀ x : D.Om, ∃ P : Polynomial D.Om, P ≠ 0 ∧
    (∀ j, P.coeff j ∈ Subfield.closure {y | ∃ i, y ∈ t i}) ∧ P.eval x = 0) ∧
  ∃ al : MarkedLineGaloisGroup l (aStar n t) ≃ₜ* π.ker, Mark π.ker c l (aStar n t) al ∧
    ∀ (g : HE.GK K) (gh : MarkedLineTower l (aStar n t) ≃+* MarkedLineTower l (aStar n t)), FixesLineCoordinate l (aStar n t) gh →
      (∀ y : AlgebraicClosure D.Om, ∃ y', gh (cM l (aStar n t) y) = cM l (aStar n t) y') →
      (∀ x : D.Om, gh (cM l (aStar n t) (algebraMap D.Om _ x)) = cM l (aStar n t) (algebraMap D.Om _ (g • x))) →
      ∃ e : E, π e = g ∧ Rel π.ker l (aStar n t) gh al e

end Seams

end HR
end G
end PadicSections
