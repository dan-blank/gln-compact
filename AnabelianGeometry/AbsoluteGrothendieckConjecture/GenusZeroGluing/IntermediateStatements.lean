import AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.Defs

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open NumberField IsDedekindDomain
open AbsoluteGrothendieck.SecondMomentDistributions (ProP IsHom)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Imm Eps Pre0 IsCyclotomicMarking Geo uu)
noncomputable section
variable (l : ℕ) [Fact l.Prime]

def IsMarkedMap {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] (pr : E →* AbsGaloisGroup₂ k) (ε : ℕ+ → Kb k) {n : ℕ}
    (z : Fin n → pr.ker) (K : Type) [Field K] (y : Fin n → K) {Ω : Type} [Field Ω] [Algebra K Ω]
    [Algebra (RatFunc K) Ω] (ι : Kb k →+* Ω) (π : (Ω ≃ₐ[RatFunc K] Ω) →* E) : Prop :=
  Continuous π ∧ (∀ (γ : Ω ≃ₐ[RatFunc K] Ω) (s : Kb k), ι (pr (π γ) s) = γ (ι s)) ∧
  (∀ γ : Ω ≃ₐ[RatFunc K] Ω, Out K y γ → π γ = 1) ∧
  ∀ c : Fin n, ∃ (ν : Ω ≃ₐ[RatFunc K] Ω) (f : pr.ker), Can K (fun M : ℕ+ => ι (ε M)) (algebraMap K Ω (y c)) ν ∧
    π ν = ((f * z c * f⁻¹ : pr.ker) : E)
end
noncomputable section
def Can_Cut : Prop := ∀ (K : Type) [Field K] [CharZero K] (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω]
    [IsAlgClosure (RatFunc K) Ω] (ζ : ℕ+ → Ω) (a : K),
    (∀ M : ℕ+, IsPrimitiveRoot (ζ M) (M : ℕ)) → (∀ M N : ℕ+, ζ (M * N) ^ (N : ℕ) = ζ M) →
    (∃ ν : Ω ≃ₐ[RatFunc K] Ω, Can K ζ (algebraMap K Ω a) ν) ∧
    ∀ ν ν' : Ω ≃ₐ[RatFunc K] Ω, Can K ζ (algebraMap K Ω a) ν → Can K ζ (algebraMap K Ω a) ν' →
      ∃ g ∈ Geo K Ω, ν' = g * ν * g⁻¹
def Dcp_Cut : Prop := ∀ (k : Type) [Field k] [NumberField k] (K : Type) [Field K] [Algebra k K]
    (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω]
    [IsAlgClosure (RatFunc K) Ω] (ι : Kb k →+* Ω), IsEmbeddingOverBase K ι → ∀ σ ∈ EmbeddingDecompositionGroup K ι,
    ∃ γ : Ω ≃ₐ[RatFunc K] Ω, ∀ s : Kb k, ι (σ s) = γ (ι s)
variable (l : ℕ) [Fact l.Prime]
end
end AbsoluteGrothendieck.GenusZeroProLGluing
