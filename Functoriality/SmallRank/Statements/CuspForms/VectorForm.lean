import Mathlib

open NumberField IsDedekindDomain MeasureTheory Polynomial

noncomputable section
namespace UnitaryCuspidalRepresentation

abbrev Fin' (K : Type) [Field K] := HeightOneSpectrum (𝓞 K)
abbrev 𝔸 (K : Type) [Field K] [NumberField K] := AdeleRing (𝓞 K) K
abbrev AdelicGL₃ (n : ℕ) (K : Type) [Field K] [NumberField K] := GL (Fin n) (𝔸 K)

section Defs
variable {n : ℕ} {K : Type} [Field K] [NumberField K]

instance instMeasurableSpaceGA : MeasurableSpace (AdelicGL₃ n K) := borel _

def adeleProjFinitePlace (v : Fin' K) : 𝔸 K →+* v.adicCompletion K :=
  (RestrictedProduct.evalRingHom (fun w : Fin' K => w.adicCompletion K)
    (B := fun w => w.adicCompletionIntegers K) (𝓕 := Filter.cofinite) v).comp
    (RingHom.snd (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K))

def adeleProjInfinitePlace (v : InfinitePlace K) : 𝔸 K →+* v.Completion :=
  (Pi.evalRingHom (fun w : InfinitePlace K => w.Completion) v).comp
    (RingHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K))

def trivAt (n : ℕ) : InfinitePlace K ⊕ Fin' K → Subgroup (AdelicGL₃ n K)
  | .inl v => (Matrix.GeneralLinearGroup.map (adeleProjInfinitePlace v)).ker
  | .inr v => (Matrix.GeneralLinearGroup.map (adeleProjFinitePlace v)).ker

def LocalGLSubgroup (n : ℕ) (p : InfinitePlace K ⊕ Fin' K) : Subgroup (AdelicGL₃ n K) :=
  ⨅ (p' : InfinitePlace K ⊕ Fin' K) (_ : p' ≠ p), trivAt n p'

def LocalIntegralGL (n : ℕ) (v : Fin' K) : Set (AdelicGL₃ n K) :=
  {k | k ∈ LocalGLSubgroup n (.inr v) ∧ ∀ i j, adeleProjFinitePlace v (k.val i j) ∈ v.adicCompletionIntegers K ∧
    adeleProjFinitePlace v ((k⁻¹).val i j) ∈ v.adicCompletionIntegers K}

def rat (n : ℕ) (K : Type) [Field K] [NumberField K] : Subgroup (AdelicGL₃ n K) :=
  (Matrix.GeneralLinearGroup.map (algebraMap K (𝔸 K))).range

def cen (n : ℕ) (K : Type) [Field K] [NumberField K] : Subgroup (AdelicGL₃ n K) :=
  (Matrix.GeneralLinearGroup.scalar (Fin n)).range

def unip (n r : ℕ) (K : Type) [Field K] [NumberField K] : Set (AdelicGL₃ n K) :=
  {u | ∀ i j : Fin n, ¬ (i.val < r ∧ r ≤ j.val) →
    u.val i j = (1 : Matrix (Fin n) (Fin n) (𝔸 K)) i j}

def IsQuotMeasure (N Γ : Set (AdelicGL₃ n K)) (ν : Measure (AdelicGL₃ n K)) : Prop :=
  IsProbabilityMeasure ν ∧ ν Nᶜ = 0 ∧
  ∀ Φ : AdelicGL₃ n K → ℂ, ContinuousOn Φ N → (∃ C, ∀ x ∈ N, ‖Φ x‖ ≤ C) →
    (∀ γ ∈ Γ, ∀ x ∈ N, Φ (γ * x) = Φ x) →
    ∀ h ∈ N, ∫ x, Φ (x * h) ∂ν = ∫ x, Φ x ∂ν

def residueCardinality₂ (v : Fin' K) : ℕ := Ideal.absNorm v.asIdeal

def heckeDoubleCoset (n : ℕ) (v : Fin' K) (j : ℕ) : Set (AdelicGL₃ n K) :=
  {h | h ∈ LocalGLSubgroup n (.inr v) ∧ ∃ k₁ ∈ LocalIntegralGL n v, ∃ k₂ ∈ LocalIntegralGL n v, ∃ ϖ : v.adicCompletion K,
    Valued.v ϖ = WithZero.exp (-1 : ℤ) ∧
    ((k₁ * h * k₂).val.map (adeleProjFinitePlace v)) = Matrix.diagonal fun i : Fin n => if i.val < j then ϖ else 1}

def HeckeEigen (φ : AdelicGL₃ n K → ℂ) (v : Fin' K) (j : ℕ) (c : ℂ) : Prop :=
  ∃ R : Finset (AdelicGL₃ n K), (∀ r ∈ R, r ∈ heckeDoubleCoset n v j) ∧
    (∀ h ∈ heckeDoubleCoset n v j, ∃! r, r ∈ R ∧ r⁻¹ * h ∈ LocalIntegralGL n v) ∧
    ∀ g, ∑ r ∈ R, φ (g * r) = c * φ g

def HasSatake (φ : AdelicGL₃ n K → ℂ) (v : Fin' K) (α : Multiset ℂ) : Prop :=
  (∀ k ∈ LocalIntegralGL n v, ∀ g, φ (g * k) = φ g) ∧ α.card = n ∧
  ∀ j, 1 ≤ j → j ≤ n →
    HeckeEigen φ v j ((Real.sqrt (residueCardinality₂ v) : ℂ) ^ (j * (n - j)) * α.esymm j)

end Defs

structure Cusp (n : ℕ) (K : Type) [Field K] [NumberField K] where
  φ : AdelicGL₃ n K → ℂ
  pos : 0 < n
  ne_zero : φ ≠ 0
  cont : Continuous φ
  bdd : ∃ C, ∀ g, ‖φ g‖ ≤ C
  left_inv : ∀ γ ∈ rat n K, ∀ g, φ (γ * g) = φ g
  central : ∀ z ∈ cen n K, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ g, φ (z * g) = c * φ g
  cuspidal : ∀ r, 0 < r → r < n → ∀ ν, IsQuotMeasure (unip n r K) (unip n r K ∩ rat n K) ν →
    ∀ g, ∫ u, φ (u * g) ∂ν = 0
  hecke : ∀ᶠ v in Filter.cofinite, ∃ α, HasSatake φ v α

structure IsobaricSum₃ (N : ℕ) (K : Type) [Field K] [NumberField K] where
  m : ℕ
  d : Fin m → ℕ
  sum_d : ∑ i, d i = N
  π : (i : Fin m) → Cusp (d i) K
  s : Fin m → ℝ

section Defs2
variable {n : ℕ} {K : Type} [Field K] [NumberField K]

def IsobaricSum₃.Unitary (P : IsobaricSum₃ n K) : Prop := ∀ i, P.s i = 0

def coeff (π : Cusp n K) (ν : Measure (AdelicGL₃ n K)) (h : AdelicGL₃ n K) : ℂ :=
  ∫ g, π.φ (g * h) * (starRingEnd ℂ) (π.φ g) ∂ν

def IsAutMeasure (ν : Measure (AdelicGL₃ n K)) : Prop :=
  IsQuotMeasure Set.univ (cen n K ⊔ rat n K : Subgroup (AdelicGL₃ n K)) ν

def Cusp.TemperedAt (π : Cusp n K) (p : InfinitePlace K ⊕ Fin' K) : Prop :=
  ∀ ν, IsAutMeasure ν → ∀ μ : Measure (LocalGLSubgroup n p), μ.IsHaarMeasure →
    ∀ C : Set (LocalGLSubgroup n p), IsCompact C → ∀ ε > (0 : ℝ),
      ∃ (m : ℕ) (f : Fin m → LocalGLSubgroup n p → ℂ), (∀ i, Continuous (f i) ∧ HasCompactSupport (f i)) ∧
        ∀ h ∈ C, ‖coeff π ν h - ∑ i, ∫ x, f i (x * h) * (starRingEnd ℂ) (f i x) ∂μ‖ < ε

def Cusp.SatakeTemperedAt (π : Cusp n K) (v : Fin' K) : Prop :=
  ∀ α, HasSatake π.φ v α → ∀ a ∈ α, ‖a‖ = 1

def Cusp.Tempered (π : Cusp n K) : Prop :=
  (∀ v, π.SatakeTemperedAt v) ∧ ∀ p, π.TemperedAt p

end Defs2

end UnitaryCuspidalRepresentation
