import AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.IntermediateStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Statement

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open NumberField IsDedekindDomain Filter Topology
open AbsoluteGrothendieck.SecondMomentDistributions (ProP IsHom)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ IsPlaceOverPoint Ine Geo Imm)
noncomputable section
variable (l : ℕ) [Fact l.Prime]

section Gp
variable {F : Type} [Group F] [TopologicalSpace F]
def IsPadicPower₂ (x : F) (u : ℤ_[l]) (y : F) : Prop := ∃ e : Multiplicative ℤ_[l] →* F,
  Continuous e ∧ e (Multiplicative.ofAdd 1) = x ∧ y = e (Multiplicative.ofAdd u)
def Fre {r : ℕ} (b : Fin r → F) : Prop := ProP l F ∧
  ∀ (P : Type) [Group P] [Finite P], IsPGroup l P → ∀ a : Fin r → P,
    ∃! t : F →* P, IsLocallyConstant t ∧ ∀ i : Fin r, t (b i) = a i
def A1 {n : ℕ} (x : Fin n → F) (a : MulAut F) : Prop := Continuous a ∧ ∀ c : Fin n, IsConj (a (x c)) (x c)
variable {G : Type} [Group G] [TopologicalSpace G]
def Cov (χ : G →* ℤ_[l]ˣ) (G' : Subgroup G) (𝒟 : Set (Subgroup G)) : Prop :=
  G'.Normal ∧ (G' : Set G) ⊆ closure {σ : G | ∃ D ∈ 𝒟, ∃ τ : G, ∃ δ ∈ D, σ = τ * δ * τ⁻¹} ∧
  ∀ D ∈ 𝒟, ∃ σ ∈ D, σ ∈ G' ∧ ¬ IsOfFinOrder (χ σ)
end Gp

section Ex
variable {G : Type} [Group G] [TopologicalSpace G] {E : Type} [Group E] [TopologicalSpace E]
  {E' : Type} [Group E'] [TopologicalSpace E']
def IsMarkedExtension₂ (χ : G →* ℤ_[l]ˣ) (pr : E →* G) {n : ℕ} (x : Fin n → pr.ker) : Prop :=
  Continuous pr ∧ Function.Surjective pr ∧ ∀ (e : E) (c : Fin n), ∃ g : pr.ker,
    IsPadicPower₂ l (x c) (χ (pr e) : ℤ_[l]) (g * MulAut.conjNormal e (x c) * g⁻¹)
def Eqv (D : Subgroup G) (pr : E →* G) (pr' : E' →* G) (θ : pr'.ker ≃* pr.ker) : Prop :=
  ∀ e' : E', pr' e' ∈ D → ∃ e : E, pr e = pr' e' ∧
    ∀ f : pr'.ker, θ (MulAut.conjNormal e' f) = MulAut.conjNormal e (θ f)
def Iso (D : Subgroup G) (pr : E →* G) (pr' : E' →* G) {n : ℕ} (x : Fin n → pr.ker) (x' : Fin n → pr'.ker)
    (θ : pr'.ker ≃* pr.ker) : Prop :=
  Continuous θ ∧ (∀ c : Fin n, IsConj (θ (x' c)) (x c)) ∧ Eqv D pr pr' θ
def IsMarkedExtensionIso (pr : E →* G) (pr' : E' →* G) {n : ℕ} (x : Fin n → pr.ker) (x' : Fin n → pr'.ker) (Φ : E' ≃* E) : Prop :=
  Continuous Φ ∧ (∀ e' : E', pr (Φ e') = pr' e') ∧
    ∀ c : Fin n, ∃ g ∈ pr.ker, Φ (x' c : E') = g * (x c : E) * g⁻¹
omit [Fact l.Prime] in
def ProLResidual (F : Subgroup E) : Subgroup E :=
  (⨅ V : {V : Subgroup F // V.Normal ∧ IsOpen (V : Set F) ∧ ∃ a : ℕ, V.index = l ^ a}, V.1).map F.subtype
end Ex

section Ar
def chi (k : Type) [Field k] : AbsGaloisGroup₂ k →* ℤ_[l]ˣ :=
  (cyclotomicCharacter (Kb k) l).comp (MulSemiringAction.toRingAut (AbsGaloisGroup₂ k) (Kb k))
def EmbeddingDecompositionGroup {k : Type} [Field k] (K : Type) [Field K] {Ω : Type} [Field Ω] [Algebra K Ω] (ι : Kb k →+* Ω) :
    Subgroup (AbsGaloisGroup₂ k) where
  carrier := {σ | ∀ (z : Kb k) (c : K), ι z = algebraMap K Ω c → σ z = z}
  one_mem' := fun _ _ _ => rfl
  mul_mem' := fun {a b} ha hb z c h => by rw [AlgEquiv.mul_apply, hb z c h, ha z c h]
  inv_mem' := fun {a} ha z c h => by
    have h1 : a⁻¹ (a z) = z := a.symm_apply_apply z
    rwa [ha z c h] at h1
def IsEmbeddingOverBase {k : Type} [Field k] (K : Type) [Field K] [Algebra k K] {Ω : Type} [Field Ω] [Algebra K Ω]
    (ι : Kb k →+* Ω) : Prop := ∀ c : k, ι (algebraMap k (Kb k) c) = algebraMap K Ω (algebraMap k K c)
variable (K : Type) [Field K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
def Can (ζ : ℕ+ → Ω) (a : Ω) (ν : Ω ≃ₐ[RatFunc K] Ω) : Prop := ∃ O : ValuationSubring Ω, IsPlaceOverPoint K O a ∧ Ine K O ν ∧
  ∀ (M : ℕ+) (r : Ω), r ^ (M : ℕ) = algebraMap (RatFunc K) Ω RatFunc.X - a → ν r = ζ M * r
def Out {n : ℕ} (y : Fin n → K) (γ : Ω ≃ₐ[RatFunc K] Ω) : Prop := ∃ (O : ValuationSubring Ω) (a : Ω),
  IsPlaceOverPoint K O a ∧ (∀ c : Fin n, a ≠ algebraMap K Ω (y c)) ∧ Ine K O γ
omit [Fact l.Prime] in
def InL {n : ℕ} (y : Fin n → K) (γ : Ω ≃ₐ[RatFunc K] Ω) : Prop := ∃ h : γ ∈ Geo K Ω,
  ∀ V : Subgroup (Geo K Ω), V.Normal → IsOpen (V : Set (Geo K Ω)) → (∃ a : ℕ, V.index = l ^ a) →
    (∀ δ : Geo K Ω, Out K y (δ : Ω ≃ₐ[RatFunc K] Ω) → δ ∈ V) → (⟨γ, h⟩ : Geo K Ω) ∈ V
end Ar

end
end AbsoluteGrothendieck.GenusZeroProLGluing
