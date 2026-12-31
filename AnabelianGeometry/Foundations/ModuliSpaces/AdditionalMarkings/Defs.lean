import AnabelianGeometry.Foundations.ModuliSpaces.TowerGroups.PairStatements

namespace PadicSections
namespace G
namespace LabelledCurveModuli
open B HR
noncomputable section
section
variable {k : Type} [Field k] {n : ℕ} (X : Cu k n)
def Cu.ad {s : ℕ} (P : Fin (s + 1) → HPlace k X.L) : Cu k (s + n + 1) :=
  { L := X.L, A := X.A, S := Fin.cons (P 0) (Fin.append (Fin.tail P) X.S) }
end
end
end LabelledCurveModuli

namespace AdditionalMarkingTuples
open B HR LabelledCurveModuli
noncomputable section
section
variable {k : Type} [Field k] {n : ℕ} (X : Cu k n) (g : ℕ)
def IsAdditionalMarkingBasis {s : ℕ} (P : Fin (s + 1) → HPlace k X.L) (x : ℕ → X.L) (y : CanonicalBasisIndex g (s + n) → k) : Prop :=
  Function.Injective (X.ad P).S ∧ (X.ad P).IsCanonicalBasis g x y
abbrev I0 (g n : ℕ) : Type := CanonicalBasisIndex g (2 * g + 2 + n)
def TT (𝓛 : Finset (MvPolynomial (I0 g n) ℤ)) : Set (Fin (2 * g + 2 + 1) → HPlace k X.L) :=
  {P | ∃ x y, IsAdditionalMarkingBasis X g P x y ∧ ∀ F ∈ 𝓛, MvPolynomial.aeval y F = 0}
end
variable {n : ℕ} {p : ℕ} {K : Type} [Field K] (Β : BadPlacesBaseData p K) (X : ValuationSubring K → Cu (kF (K := K) p) n) (ph : ∀ v, (X v).A ≃+* (X v).A)
end
end AdditionalMarkingTuples
end G
end PadicSections
