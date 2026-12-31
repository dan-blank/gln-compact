import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.Axioms
import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Defs
import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Statement
import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.TorsionFree

noncomputable section

namespace PadicSections
namespace G

variable {l : ℕ}

abbrev sdPi (D : SdDatum l) (x : D.E) : DatumQuotientGroup D := (x : DatumQuotientGroup D)

def generatorClosedSubgroup (D : SdDatum l) (i : Option (Fin D.r)) : Subgroup D.E :=
  (Subgroup.zpowers (sdGen D i)).topologicalClosure

def sdPush (D : SdDatum l) (ph : DatumQuotientGroup D ≃ₜ* DatumQuotientGroup D) (q : ℕ)
    (rho : DatumQuotientGroup D → ℕ → (D.E ≃ₜ* D.E)) : Prop :=
  q % l = 1 ∧
  (∀ (g g' : DatumQuotientGroup D) (s s' : ℕ), ∃ j ∈ sdJ D, ∀ x : D.E,
      rho g s (rho g' s' x) = j * rho (g * (⇑ph)^[s] g') (s + s') x * j⁻¹) ∧
  (∀ (g : DatumQuotientGroup D) (s : ℕ) (x : D.E), sdPi D (rho g s x) = g * (⇑ph)^[s] (sdPi D x) * g⁻¹) ∧
  (∀ (g : DatumQuotientGroup D) (s : ℕ), ∃ j ∈ sdJ D, rho g s D.de = j * D.de ^ (q ^ s) * j⁻¹) ∧
  (∀ (g : DatumQuotientGroup D) (s : ℕ) (i : Fin D.r), ∃ (i' : Fin D.r) (w : D.E),
      (generatorClosedSubgroup D (some i)).map (rho g s).toMulEquiv.toMonoidHom =
        (generatorClosedSubgroup D (some i')).map (MulAut.conj w).toMonoidHom) ∧
  ∀ U : Subgroup D.E, U.Normal → IsOpen (U : Set D.E) →
    ∃ V : Set (DatumQuotientGroup D), IsOpen V ∧ (1 : DatumQuotientGroup D) ∈ V ∧ ∀ g ∈ V, ∃ j ∈ sdJ D, ∀ x : D.E,
      rho g 0 x * (j * x * j⁻¹)⁻¹ ∈ U


def freeRankFormulaByCharacters (D : SdDatum l) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ CgD l (⊤ : Subgroup D.E) d ∧
    ∀ H : Subgroup D.E, IsOpen (H : Set D.E) → CgD l H (H.index * (d - 1) + 1)

def characterLiftRankFormula (D : SdDatum l) : Prop :=
  CgLift l (DatumQuotientGroup D) ∧
    (∃ m : ℕ, 0 < m ∧ ∀ H : Subgroup (DatumQuotientGroup D), IsOpen (H : Set (DatumQuotientGroup D)) →
      CgD l H ((if D.r = 0 then 2 else 1) + H.index * m)) ∧
    (∀ i : Fin D.r, quotientPlaceGenerators D i ≠ 1) ∧
    ∀ (i j : Fin D.r) (w : DatumQuotientGroup D),
      (∃ z ∈ (Subgroup.zpowers (quotientPlaceGenerators D i)).topologicalClosure,
        w * z * w⁻¹ ≠ 1 ∧ w * z * w⁻¹ ∈ (Subgroup.zpowers (quotientPlaceGenerators D j)).topologicalClosure) →
      i = j ∧ w ∈ (Subgroup.zpowers (quotientPlaceGenerators D i)).topologicalClosure

def sdEigC (D : SdDatum l) (ph : DatumQuotientGroup D ≃ₜ* DatumQuotientGroup D) : Prop :=
  ∀ (ga : DatumQuotientGroup D) (s : ℕ), 1 ≤ s → CgEigF l ((ph.toMulEquiv ^ s).trans (MulAut.conj ga))

structure SdFull (l : ℕ) where
  D : SdDatum l
  ph : DatumQuotientGroup D ≃ₜ* DatumQuotientGroup D
  q : ℕ
  rho : DatumQuotientGroup D → ℕ → (D.E ≃ₜ* D.E)
  fr : freeRankFormulaByCharacters D
  res : sdRes D
  nm : sdNm D
  rk : characterLiftRankFormula D
  pl : sdProLAut D ph
  eig : sdEigC D ph
  push : sdPush D ph q rho

end G
end PadicSections

end
