import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.Defs

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B LabelledGroupData

variable {U : Ultrafilter ℕ} {k L A : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)] [∀ i, Field (A i)] [∀ i, Algebra (L i) (A i)]
  {Q : Type} [Group Q] {g : ℤ} {p l m b n : ℕ}
  (S : Fin n → ∀ i, HPlace (k i) (L i))
  (nu : ∀ i, towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i) →* Q) (ze : ∀ i, k i)
  (Sf : Type) [Field Sf] [Algebra (UP U k) Sf] (iota : Sf →ₐ[UP U k] UP U L)
  (pl : (∀ i, HPlace (k i) (L i)) → HPlace (UP U k) Sf)
  (As : Type) [Field As] [Algebra Sf As]

def FramedCurveLimitHypothesesGeneral : Prop :=
  Std (k := k) (L := L) g ∧ p.Prime ∧ (∀ i, CharP (k i) p) ∧ (∀ i, V.IsAlgebraicOverFiniteField (k i)) ∧ l.Prime ∧
  (∀ i, (l : k i) ≠ 0) ∧ (∀ i, IsAlgClosed (A i) ∧ Algebra.IsAlgebraic (L i) (A i)) ∧
  (∀ i, Function.Injective (fun c => S c i) ∧ twHypS (Set.range fun c => S c i) ∧
    Function.Surjective (nu i) ∧
    (nu i).ker = FrattiniFrame.frattiniSeries₂ (towerGaloisGroup₂ (k i) (L i) (A i) l (Set.range fun c => S c i)) l m ∧
    IsPrimitiveRoot (ze i) (l ^ b)) ∧
  Set.range iota = BoundedDegreeClasses (k := k) U ∧
  (∀ P (x : Sf), x ∈ (pl P).1 ↔ iota x ∈ limitPlaceSet (U := U) P) ∧ Function.Surjective pl ∧
  (∀ P Q, pl P = pl Q ↔ ∀ᶠ i in (U : Filter ℕ), P i = Q i) ∧ IsAlgClosed As ∧ Algebra.IsAlgebraic Sf As

def LimitLayerDataAgreeGeneral : Prop :=
  FramedCurveLimitHypothesesGeneral (U := U) (g := g) (p := p) (m := m) (b := b) S nu ze Sf iota pl As →
    ∀ (J : As →+* UP U A) (nuL : towerGaloisGroup₂ (UP U k) Sf As l (Sst S Sf pl) →* Q),
      IsLimNu (m := m) S nu Sf iota pl As J nuL →
      ∀ (s : ℕ) (P : Fin s → ∀ i, HPlace (k i) (L i)),
        (∀ i, Function.Injective (fun a => P a i) ∧ ∀ a c, P a i ≠ S c i) → ∀ j : ℕ,
        ∀ᶠ i in (U : Filter ℕ),
          Same (FrattiniFrame.dat (k i) (L i) (A i) l m b j (fun c => S c i) (nu i) (ze i) (fun a => P a i))
            (FrattiniFrame.dat (UP U k) Sf As l m b j (fun c => pl (S c)) nuL (mk U ze) (fun a => pl (P a)))

end UltralimitFunctionField
end G
end PadicSections
