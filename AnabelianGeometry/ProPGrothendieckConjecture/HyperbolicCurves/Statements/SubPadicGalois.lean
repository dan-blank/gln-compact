import AnabelianGeometry.ProPGrothendieckConjecture.UnramifiedQuotientStatement

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
section
variable (p : ℕ) [Fact p.Prime] (P : Set ℕ) {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω) (C : Set (ValuationSubring L))
variable (K) in
def IsGaloisOverSubPadic : Prop := ∃ (k : Type) (_ : Field k) (_ : Algebra k K), IsGalois k K ∧ IsSubPadic p k
def HasInfiniteOuterImage₂ : Prop := ∀ U : OpenSubgroup (Ω ≃ₐ[L] Ω), ∃ s ∈ U, ∀ t ∈ Ge L, ∃ u ∈ Ge L, t * s * u * (t * s)⁻¹ * u⁻¹ ∉ (NuS L C P).map (Ge L).subtype
def IsNonconstantCoveringUnit (u : Ω) : Prop := Transcendental K u ∧ (∀ s ∈ NuS L C P, s.1 u = u) ∧ ∀ V, IsPlaceTrivialOnConstants K V → V.comap (algebraMap L Ω) ∉ C → V.valuation u = 1
variable (K) in
def MissesAlgebraicNumber : Prop := ∃ f : Polynomial ℤ, 0 < f.natDegree ∧ ¬ (f.map (Int.castRingHom K)).Splits
end
def AV' (T : ℕ → Set ℕ → (_ _ _ _ _ _ : Prop) → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (K Ω Ω' E : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    [Field Ω'] [Algebra K Ω'] [IsAlgClosed Ω'] (L : IntermediateField K Ω) [Algebra.IsAlgebraic L Ω] (L' : IntermediateField K Ω') [Algebra.IsAlgebraic L' Ω']
    (C' : Set (ValuationSubring L')) (A : Finset Ω) (e : algebraicClosure K Ω' ≃ₐ[K] algebraicClosure K Ω) [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [T2Space E] (φ : (Ω ≃ₐ[L] Ω) →* E) (j : (Ω' ≃ₐ[L'] Ω') →* E), p ≠ 2 → p ∈ P → IsGaloisOverSubPadic p K → L = IntermediateField.adjoin K A →
    L'.FG → Algebra.trdeg K L' = 1 → C'.Finite → Continuous j → Function.Surjective j → j.ker = (NuS L' C' P).map (Ge L').subtype →
    (∃ x y : Ge L', x * y * x⁻¹ * y⁻¹ ∉ NuS L' C' {p}) → Continuous φ → IsOpen (φ.range : Set E) →
    (∀ V : ValuationSubring Ω, (∀ c, algebraMap K Ω c ∈ V) → (A : Set Ω) ⊆ V → ∀ s : Ω ≃ₐ[L] Ω, (∀ x ∈ V, V.valuation (s x - x) < 1) → φ s = 1) →
    (∀ s t, φ s = j t → ∀ x y : algebraicClosure K Ω', (y : Ω') = t x → (e y : Ω) = s (e x)) →
    T p P (∃ u, IsNonconstantCoveringUnit P L' C' u) (NuS L' C' {p} ≠ NuS L' ∅ {p}) (∃ u, IsNonconstantCoveringUnit P L' C' u ∧ IsNonconstantCoveringUnit P L' C' (1 - u)) (HasInfiniteOuterImage₂ P L' C') (MissesAlgebraicNumber K)
      (∃! f : L' →ₐ[K] L, ∃ θ : Ω' →ₐ[K] Ω, (∀ x : algebraicClosure K Ω', θ x = e x) ∧ (∀ z : L', θ z = f z) ∧ ∀ s t, (∀ x, θ (t x) = s (θ x)) → j t = φ s)
def NPa : Prop := AV' fun _ _ _ c _ i _ g => c → i → g
def NPn : Prop := AV' fun _ _ _ _ _ i _ g => i → g
def FullGroupMapsGeometric : Prop := AV' fun _ P _ _ t _ m g => P = Set.univ → t → m → g
def NonclosedMissesAlgebraic : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharZero K], ¬ IsAlgClosed K → (Algebra.IsAlgebraic ℚ K → MissesAlgebraicNumber K) ∧ ∀ [Algebra ℚ_[p] K], Algebra.IsAlgebraic ℚ_[p] K → MissesAlgebraicNumber K
end ProPGrothendieck.HyperbolicCurves
