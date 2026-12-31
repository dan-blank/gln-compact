import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.CyclicSubgroups

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
def IsGaloisTowerOverSubPadic (p : ℕ) [Fact p.Prime] : ℕ → ∀ (K : Type) [Field K], Prop
  | 0 => fun K _ => IsSubPadic p K
  | n + 1 => fun K _ => ∃ (k : Type) (_ : Field k) (_ : Algebra k K), IsGalois k K ∧ IsGaloisTowerOverSubPadic p n k
def ForAllMapsOverTower (n : ℕ) (T : ℕ → Set ℕ → (_ _ _ _ _ _ : Prop) → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (K Ω Ω' E : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    [Field Ω'] [Algebra K Ω'] [IsAlgClosed Ω'] (L : IntermediateField K Ω) [Algebra.IsAlgebraic L Ω] (L' : IntermediateField K Ω') [Algebra.IsAlgebraic L' Ω']
    (C' : Set (ValuationSubring L')) (A : Finset Ω) (e : algebraicClosure K Ω' ≃ₐ[K] algebraicClosure K Ω) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [T2Space E] (φ : (Ω ≃ₐ[L] Ω) →* E) (j : (Ω' ≃ₐ[L'] Ω') →* E), p ≠ 2 → p ∈ P → IsGaloisTowerOverSubPadic p n K → L = IntermediateField.adjoin K A →
    L'.FG → Algebra.trdeg K L' = 1 → C'.Finite → Continuous j → Function.Surjective j → j.ker = (NuS L' C' P).map (Ge L').subtype →
    (∃ x y : Ge L', x * y * x⁻¹ * y⁻¹ ∉ NuS L' C' {p}) → Continuous φ → IsOpen (φ.range : Set E) →
    (∀ V : ValuationSubring Ω, (∀ c, algebraMap K Ω c ∈ V) → (A : Set Ω) ⊆ V → ∀ s : Ω ≃ₐ[L] Ω, (∀ x ∈ V, V.valuation (s x - x) < 1) → φ s = 1) →
    (∀ s t, φ s = j t → ∀ x y : algebraicClosure K Ω', (y : Ω') = t x → (e y : Ω) = s (e x)) →
    T p P (C' = ∅) (Algebra.trdeg K L = 1) (HasTripodInfiniteImage {p} K) (HasInfiniteOuterImage₂ P L' C') (MissesAlgebraicNumber K)
      (∃! f : L' →ₐ[K] L, ∃ θ : Ω' →ₐ[K] Ω, (∀ x : algebraicClosure K Ω', θ x = e x) ∧ (∀ z : L', θ z = f z) ∧ ∀ s t, (∀ x, θ (t x) = s (θ x)) → j t = φ s)
def TowerMapsGeometric : Prop := ∀ n, ForAllMapsOverTower n fun _ P _ _ t i m g => i ∨ t ∨ P = Set.univ ∧ m → g
end ProPGrothendieck.HyperbolicCurves
