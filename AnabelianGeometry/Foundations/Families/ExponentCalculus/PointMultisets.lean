import Mathlib
import AnabelianGeometry.Foundations.Families.ExponentCalculus.FixedPointBrackets

noncomputable section
set_option linter.unusedSectionVars false

namespace PadicSections
namespace G
namespace HR

open B FrattiniFrame

variable {p l n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* HE.GK K}

namespace PointwiseUnitMultisets

open SupportedGroupRingBracket BracketAtFixedPoints

variable (X : ExponentCalculusContext p l n π) {ι : Type}
  (H : ι → (s : {s // s ∈ X.PL}) → (Fin X.r₀ → HPlace (kF (K := K) p) (X.C.L s.1)) → X.C.L s.1)
  (rh : ι → KKs (l := l) X.b X.q' → ℕ)

open Classical in
def P5 (t : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 X.r₀) (i : ι) (k : KKs (l := l) X.b X.q')
    (α : Multiset (kF (K := K) p)ˣ) : Prop :=
  α.card = rh i k ∧ α.prod ^ X.q' = 1 ∧
        ∀ j : ℕ, 1 ≤ j →
          weightedOrbitZeta (phA (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 1 t ^ j) (fun y =>
            if plH X.C X.PL X.Gla X.m X.b t.1.1 (y 0) =
                Sum.elim (X.C.S t.1.1.s) (furtherPlacesOnCurve X.C X.PL X.Gla X.m X.b t) X.c then 0 else
              valAt (plH X.C X.PL X.Gla X.m X.b t.1.1 (y 0))
                  (H i (tsub X.C X.PL X.Gla X.m X.b t) (furtherPlacesOnCurve X.C X.PL X.Gla X.m X.b t)) ^
                ((k : ℕ) * ((p ^ (t.1.2.1 * j) - 1) / X.q'))) =
            (α.map fun a => (1 - PowerSeries.C ((a : kF (K := K) p) ^ j) * PowerSeries.X :
              PowerSeries (kF (K := K) p))).prod

open Classical in
def al (t : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 X.r₀) (i : ι) (k : KKs (l := l) X.b X.q') :
    Multiset (kF (K := K) p)ˣ :=
  if h : ∃ α, P5 X H rh t i k α then h.choose else Multiset.replicate (rh i k) 1

def iu (s : ValuationSubring (HE.Cl K)) : (kF (K := K) p)ˣ →* (IsLocalRing.ResidueField X.PP)ˣ :=
  Units.map (X.io s).toMonoidHom

def ResidueUnitProductMultiset (t : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 X.r₀) (k : KKs (l := l) X.b X.q') :
    List ι → Multiset (IsLocalRing.ResidueField X.PP)ˣ
  | [] => {1}
  | i :: is => (al X H rh t i k).bind fun a => (ResidueUnitProductMultiset t k is).map fun e => iu X t.1.1.s a * e

def pre {N : ℕ} (t : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 (X.r₀ + N)) : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 X.r₀ :=
  ⟨t.1, fun j => t.2 (Fin.castAdd N j)⟩

end PointwiseUnitMultisets
end HR
end G
end PadicSections
