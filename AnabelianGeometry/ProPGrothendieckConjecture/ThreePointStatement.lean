import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupStatement

noncomputable section
namespace ProPGrothendieck
section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω)
def PlacesOverZeroOneInfinity (x : L) : Set (ValuationSubring L) := {W | (∀ c, algebraMap K L c ∈ W) ∧ ¬ (W.valuation x = 1 ∧ W.valuation (x - 1) = 1)}
end
def FeS (P : Set ℕ) {Q : Type} [Group Q] [TopologicalSpace Q] {r : ℕ} (a : Fin r → Q) : Prop := 2 ≤ r ∧ ∀ (G : Type) [Group G] [Finite G],
  (∀ q, q.Prime → q ∣ Nat.card G → q ∈ P) → ∀ α : Fin r → G, ∃! t : Q →* G, IsLocallyConstant t ∧ t ∘ a = α
def FreeQuotientUniqueCurveFinGen : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (K Ω Q : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L : IntermediateField K Ω) C
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] (r : ℕ) (a : Fin r → Q) (h : Ge L →* Q),
    p ≠ 2 → p ∈ P → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → Cv L C → FeS P a → Continuous h → Function.Surjective h → NuS L C P ≤ h.ker →
    (h.ker.map (Ge L).subtype).Normal → ∃! M : IntermediateField K Ω, M ≤ L ∧ Algebra.trdeg K M = 1 ∧ ∃ (D : Set (ValuationSubring M)) (i : Ge M →* Q),
      D.Finite ∧ i.ker = NuS M D P ∧ ∀ (s : Ge L) (t : Ge M), (∀ x, t.1 x = s.1 x) → i t = h s
end ProPGrothendieck
