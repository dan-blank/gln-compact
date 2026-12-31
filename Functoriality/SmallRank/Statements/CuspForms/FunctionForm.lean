import Mathlib

open NumberField IsDedekindDomain MeasureTheory Polynomial Matrix
open scoped Classical

noncomputable section
namespace CuspidalFunctoriality

variable (K : Type) [Field K] [NumberField K]

abbrev A := AdeleRing (𝓞 K) K
abbrev G (n : ℕ) := GL (Fin n) (A K)
abbrev Fin' := HeightOneSpectrum (𝓞 K)
abbrev Place := InfinitePlace K ⊕ Fin' K

variable {K}

def prF (v : Fin' K) : A K →+* v.adicCompletion K :=
  (RestrictedProduct.evalRingHom (fun w : Fin' K => w.adicCompletion K)
    (B := fun w : Fin' K => w.adicCompletionIntegers K) (𝓕 := Filter.cofinite) v).comp
    (RingHom.snd (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K))

def prI (v : InfinitePlace K) : A K →+* v.Completion :=
  (Pi.evalRingHom (fun w : InfinitePlace K => w.Completion) v).comp
    (RingHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K))

variable {n : ℕ}

def trivAt (n : ℕ) : Place K → Subgroup (G K n)
  | .inl v => (GeneralLinearGroup.map (prI v)).ker
  | .inr v => (GeneralLinearGroup.map (prF v)).ker

def LocalGLInAdelic (n : ℕ) (v : Place K) : Subgroup (G K n) := ⨅ (w : Place K) (_ : w ≠ v), trivAt n w

def Kv (n : ℕ) (v : Fin' K) : Subgroup (G K n) :=
  LocalGLInAdelic n (.inr v) ⊓ ((GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype).range.comap
    (GeneralLinearGroup.map (prF v)))

def q (v : Fin' K) : ℕ := Ideal.absNorm v.asIdeal

def heckeSet (n : ℕ) (v : Fin' K) (i : ℕ) : Set (G K n) :=
  {x | ∃ k ∈ Kv n v, ∃ k' ∈ Kv n v, ∃ t ∈ LocalGLInAdelic n (.inr v), ∃ ϖ : v.adicCompletion K,
    Valued.v ϖ = WithZero.exp (-1 : ℤ) ∧
    (GeneralLinearGroup.map (prF v) t).val = diagonal (fun j : Fin n => if j.val < i then ϖ else 1) ∧
    x = k * t * k'}

def HeckeEigen (φ : G K n → ℂ) (v : Fin' K) (i : ℕ) (c : ℂ) : Prop :=
  ∃ s : Finset (G K n), (s : Set (G K n)) ⊆ heckeSet n v i ∧
    (∀ x ∈ heckeSet n v i, ∃! y, y ∈ s ∧ y⁻¹ * x ∈ Kv n v) ∧
    ∀ g, ∑ y ∈ s, φ (g * y) = c * φ g

def SatakeVec (φ : G K n → ℂ) (v : Fin' K) (α : Multiset ℂ) : Prop :=
  α.card = n ∧ (∀ k ∈ Kv n v, ∀ g, φ (g * k) = φ g) ∧
    ∀ i, 1 ≤ i → i ≤ n →
      HeckeEigen φ v i ((Real.sqrt (q v) : ℂ) ^ (i * (n - i)) * α.esymm i)

def blk (K : Type) [Field K] [NumberField K] (n k : ℕ) :
    AddSubgroup (Matrix (Fin n) (Fin n) (A K)) :=
  ⨅ (i : Fin n) (j : Fin n) (_ : ¬ (i.val < k ∧ k ≤ j.val)), (entryAddMonoidHom (A K) i j).ker

def blkRat (K : Type) [Field K] [NumberField K] (n k : ℕ) : AddSubgroup (blk K n k) :=
  ((algebraMap K (A K)).mapMatrix (m := Fin n)).toAddMonoidHom.range.addSubgroupOf (blk K n k)

def Cuspidal (φ : G K n → ℂ) : Prop :=
  ∀ k, 0 < k → k < n → ∀ g : G K n,
    letI : MeasurableSpace (blk K n k ⧸ blkRat K n k) := borel _
    ∀ μ : Measure (blk K n k ⧸ blkRat K n k), μ.IsAddHaarMeasure →
    ∀ f : blk K n k ⧸ blkRat K n k → ℂ,
      (∀ (X : blk K n k) (u : G K n), u.val = 1 + X.val → f X = φ (u * g)) → ∫ x, f x ∂μ = 0

structure IsCuspForm (φ : G K n → ℂ) : Prop where
  pos : 0 < n
  ne_zero : φ ≠ 0
  cont : Continuous φ
  bdd : ∃ C : ℝ, ∀ g, ‖φ g‖ ≤ C
  rat : ∀ (γ : GL (Fin n) K) g, φ (GeneralLinearGroup.map (algebraMap K (A K)) γ * g) = φ g
  central : ∀ z : (A K)ˣ, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ g, φ (GeneralLinearGroup.scalar _ z * g) = c * φ g
  cusp : Cuspidal φ
  eigen : ∀ᶠ v : Fin' K in Filter.cofinite, ∃ α, SatakeVec φ v α

def SameRep (φ ψ : G K n → ℂ) : Prop :=
  IsCuspForm ψ ∧ ∀ᶠ v : Fin' K in Filter.cofinite, ∃ α, SatakeVec φ v α ∧ SatakeVec ψ v α

def Satake (φ : G K n → ℂ) (v : Fin' K) (α : Multiset ℂ) : Prop :=
  ∃ ψ, SameRep φ ψ ∧ SatakeVec ψ v α

structure Isobaric (K : Type) [Field K] [NumberField K] (N : ℕ) where
  r : ℕ
  d : Fin r → ℕ
  φ : (i : Fin r) → G K (d i) → ℂ
  s : Fin r → ℝ
  sum_d : ∑ i, d i = N
  cusp : ∀ i, IsCuspForm (φ i)

def Isobaric.Unitary {N : ℕ} (P : Isobaric K N) : Prop := ∀ i, P.s i = 0

def Isobaric.Sat {N : ℕ} (P : Isobaric K N) (v : Fin' K) (β : Multiset ℂ) : Prop :=
  ∃ α : Fin P.r → Multiset ℂ, (∀ i, Satake (P.φ i) v (α i)) ∧
    β = ∑ i, (α i).map (fun a => a * (((q v : ℝ) ^ (-P.s i) : ℝ) : ℂ))

section Parts
variable (F : Type) [Field F] [NumberField F]

instance instSMulCommClassAlgEquivAlgebraicClosureRingOfIntegers : SMulCommClass (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (𝓞 F)
    (𝓞 (AlgebraicClosure F)) :=
  ⟨fun σ r x => by
    apply Subtype.ext
    change σ ((r • x : 𝓞 (AlgebraicClosure F)) : AlgebraicClosure F) =
      ((r • (σ • x) : 𝓞 (AlgebraicClosure F)) : AlgebraicClosure F)
    rw [Algebra.smul_def, Algebra.smul_def]
    change σ (algebraMap F _ (r : F) * (x : AlgebraicClosure F)) =
      algebraMap F _ (r : F) * σ (x : AlgebraicClosure F)
    rw [map_mul, AlgEquiv.commutes]⟩

end Parts

end CuspidalFunctoriality
