import AnabelianGeometry.HilbertianFields.SpecializationStatements
set_option autoImplicit false
namespace HilbertianFields
open Polynomial Filter Topology

def MonicRootsAlongUltrafilter {I K : Type} [Field K] (U : Ultrafilter I) (t : I → K) (g : ℕ) : Set (I → K) :=
  {ξ | ∃ h : K[X][X], h.Monic ∧ (∀ i, (h.coeff i).natDegree ≤ g) ∧ ∀ᶠ j in U, h.evalEval (t j) (ξ j) = 0}

def NewtonPolynomialApproximation : Prop := ∀ (K O : Type) [Field K] [CommRing O] [IsLocalRing O] [Algebra K O] (t β : O) (N : ℕ) (h : K[X][X]),
  ¬ IsUnit t → (h.map (evalRingHom 0)).Separable → ∃ Y : O[X], ∀ (c : K) (ξ : O), aevalAeval (c • t) ξ h = 0 →
    ¬ IsUnit (ξ - β) → t ^ N ∣ ξ - Y.eval (algebraMap K O c)
def LagrangeInterpolationOfApproximants : Prop := ∀ (K Ω J : Type) [Field K] [Field Ω] [Algebra K Ω] (C : Set K) (ξ : K → Ω) (W : J → Submodule K Ω)
  (Y : J → Polynomial Ω) (D : ℕ), C.Infinite → (∀ j, (Y j).natDegree ≤ D) → (∀ j, ∀ c ∈ C, ξ c - (Y j).eval (algebraMap K Ω c) ∈ W j) →
  (∀ Δ ∈ Submodule.span K (ξ '' C), (∀ j, Δ ∈ W j) → Δ = 0) → ∃ φ : Polynomial Ω, ∀ c ∈ C, φ.eval (algebraMap K Ω c) = ξ c
def PolynomialRootDescent : Prop := ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (C : Set K) (t : Ω) (φ : Polynomial Ω) (h : K[X][X]),
  (∀ z : Ω, IsAlgebraic K z → z ∈ Set.range (algebraMap K Ω)) → C.Infinite → t ≠ 0 → h.Monic →
  (∀ c ∈ C, aevalAeval (c • t) (φ.eval (algebraMap K Ω c)) h = 0) → ∃ P : K[X], h.IsRoot P
def PolynomialRootOfValuationRings : Prop := ∀ (K Ω J : Type) [Field K] [Field Ω] [Algebra K Ω] [Finite J] (O : J → ValuationSubring Ω) (t : Ω)
  (h : K[X][X]) (C : Set K) (ξ : K → Ω) (N : ℕ), (∀ z : Ω, IsAlgebraic K z → z ∈ Set.range (algebraMap K Ω)) →
  (∀ j c, algebraMap K Ω c ∈ O j) → t ≠ 0 → (∀ j, t⁻¹ ∉ O j) → h.Monic → (h.map (evalRingHom 0)).Separable → C.Infinite →
  (∀ c ∈ C, aevalAeval (c • t) (ξ c) h = 0) → (∀ Δ ∈ Submodule.span K (ξ '' C), (∀ j, Δ / t ^ N ∈ O j) → Δ = 0) →
  ∃ P : K[X], h.IsRoot P
def BoundedElementsValuationSubring : Prop := ∀ (I K : Type) [Field K] (U : Ultrafilter I) (v : AbsoluteValue K ℝ), ∃ O : ValuationSubring (FieldUltrapower₂ U K),
  ∀ z : I → K, ultrapowerMk₂ U z ∈ O ↔ ∃ B : ℝ, ∀ᶠ j in U, v (z j) ≤ B
def RootlessHilbertianOfLiouvilleBound : Prop := ∀ (I K J : Type) [Field K] [Finite J] [Nonempty J] (U : Ultrafilter I) (t : I → K)
  (v : J → AbsoluteValue K ℝ), (∀ j, t j ≠ 0) → (∀ i, Tendsto (fun j => v i (t j)) U (𝓝 0)) →
  (∀ g, ∃ N : ℕ, ∀ Δ ∈ Submodule.span K (MonicRootsAlongUltrafilter U t g), (∀ i, ∃ B : ℝ, ∀ᶠ j in U, v i (Δ j) ≤ B * v i (t j) ^ N) →
    ∀ᶠ j in U, Δ j = 0) → RootlessHilbertian K
def RootSpanCommonDenominator : Prop := ∀ (I K : Type) [Field K] (R : Subring K) (U : Ultrafilter I) (x y : I → K) (g : ℕ),
  (∀ z : K, ∃ a ∈ R, ∃ b ∈ R, z = a / b) → (∀ j, x j ∈ R ∧ y j ∈ R ∧ y j ≠ 0) →
  ∀ Δ ∈ Submodule.span K (MonicRootsAlongUltrafilter U (fun j => x j / y j) g), ∃ d ∈ R, d ≠ 0 ∧ ∀ᶠ j in U, IsIntegral R (d * y j ^ g * Δ j)
def RootlessHilbertianOfDiscreteSubring : Prop := ∀ (R K : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K]
  (v : AbsoluteValue K ℝ), (∀ r : R, r ≠ 0 → 1 ≤ v (algebraMap R K r)) → (∃ r : R, 1 < v (algebraMap R K r)) → RootlessHilbertian K
def AbsoluteValueExtendsToFractionField : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K] (v : AbsoluteValue R ℝ),
  ∃ w : AbsoluteValue K ℝ, ∀ r, w (algebraMap R K r) = v r
def RootlessHilbertianRatAndRatFunc : Prop := RootlessHilbertian ℚ ∧ ∀ (k : Type) [Field k], RootlessHilbertian (RatFunc k)
def FiniteOverRationalFunctionField₂ : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [Algebra.EssFiniteType k K] [Algebra.Transcendental k K],
  ∃ (k' : Type) (_ : Field k') (_ : Algebra (RatFunc k') K), FiniteDimensional (RatFunc k') K
theorem hilbertIrreducibilityFinitelyGenerated_of_ratAndRatFunc (n : HilbertianOfRootlessHilbertian) (f : HilbertianFiniteOrPurelyInseparable) (b : RootlessHilbertianRatAndRatFunc) (g : FiniteOverRationalFunctionField₂) : HilbertIrreducibilityFinitelyGenerated :=
  ⟨fun K _ _ => f ℚ K (n _ b.1) (.inl inferInstance), fun k K _ _ _ _ _ => by
    obtain ⟨k', _, _, h⟩ := g k K
    exact f (RatFunc k') K (n _ (b.2 k')) (.inl h)⟩

end HilbertianFields
