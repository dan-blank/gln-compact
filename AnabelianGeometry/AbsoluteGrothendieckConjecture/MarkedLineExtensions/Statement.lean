import AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.Defs

namespace AbsoluteGrothendieck.LocalLinesDensityOne
open NumberField IsDedekindDomain AbsoluteGrothendieck.ConfigurationProductFibres AbsoluteGrothendieck.DegreeOnePrimeRigidity
noncomputable section

def MarkedExtensionProperties : Prop := ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k) (n : ℕ) (x : Fin n → E), 3 ≤ n →
    Continuous pr → Function.Surjective pr → Pre0 pr.ker x → IsCyclotomicMarking pr x → Mark pr x
def LinesAtDensityOne : Prop := ∀ (k : Type) [Field k] [NumberField k] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) (m : ℕ)
    (x : Fin (m + 3) → E) (e : ℕ) (d : Fin (m + 2) → Fin (m + 2) → Hat k)
    (P : Set (HeightOneSpectrum (𝓞 k))), IsDegreeOrHalfDegree k e → Big e (m + 3) → Eps ε → Mark pr x → Dcl pr ε x d →
    (∀ i j : Fin (m + 2), i < j → Val (d i j)) → NumberField.Set.HasDirichletDensity P 1 →
    (∀ v ∈ P, ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (w : Valuation K (WithZero (Multiplicative ℤ))) (y : Fin (m + 2) → K),
      Good pr ε x v K w y) →
    ∃ p : Fin (m + 2) → k, p 0 = 0 ∧ p 1 = 1 ∧ Function.Injective p ∧
      (∀ i j : Fin (m + 2), i < j → ∃ u : kˣ, (u : k) = p j - p i ∧ IsImageOfUnit (d i j) u) ∧
      (∀ (v : HeightOneSpectrum (𝓞 k)) (K : Type) [Field K] [Algebra k K] (w : Valuation K (WithZero (Multiplicative ℤ)))
        (y : Fin (m + 2) → K), Good pr ε x v K w y →
        (∀ i j : Fin (m + 2), i < j → v.valuation k (p j - p i) = 1) →
        ∀ j : Fin (m + 2), w (uu y 0 j - algebraMap k K (p j)) < 1) ∧
      ∀ (v : HeightOneSpectrum (𝓞 k)) (K : Type) [Field K] [Algebra k K] (w : Valuation K (WithZero (Multiplicative ℤ)))
        (y : Fin (m + 2) → K), Imm v K w → Function.Injective y → (∀ M : ℕ+, Line pr ε x K y M 1) →
        ∀ j : Fin (m + 2), uu y 0 j = algebraMap k K (p j)
end
end AbsoluteGrothendieck.LocalLinesDensityOne
