import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Defs

namespace AbsoluteGrothendieck.PuncturedLineGroup
open NumberField IsDedekindDomain AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights Polynomial
open AbsoluteGrothendieck.DegreeOnePrimeRigidity (Hat Val)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ IsPlaceOverPoint AtI Ine Geo ClosedCyclicSubgroup₂ Eps Pre0 IsCyclotomicMarking Dcl Full Imm Gam)
open AbsoluteGrothendieck.GenusZeroProLGluing (Can CanI Out IsEmbeddingOverBase IsMarkedMapWithInfinity)
noncomputable section

def AnalyticStatement : Prop := ∀ (L : Type) [Field L] [Algebra (RatFunc ℂ) L] [FiniteDimensional (RatFunc ℂ) L]
    [IsGalois (RatFunc ℂ) L] [Algebra ℂ L] [IsScalarTower ℂ (RatFunc ℂ) L] (m : ℕ) (a : Fin m → ℂ),
    Function.Injective a →
    (∀ (c : ℂ) (V : Place ℂ L) (δ : L ≃ₐ[RatFunc ℂ] L), (∀ i : Fin m, a i ≠ c) → LiesOver V (X - C c) →
      CurveFundamentalGroupGenerators.Keeps δ V → δ = 1) →
    ∃ g : Fin m → (L ≃ₐ[RatFunc ℂ] L), (∀ i : Fin m, ∃ V : Place ℂ L, LiesOver V (X - C (a i)) ∧ CurveFundamentalGroupGenerators.Keeps (g i) V) ∧
      Subgroup.closure (Set.range g) = ⊤ ∧ ∃ V : Place ℂ L, LiesOverInfty V ∧ CurveFundamentalGroupGenerators.Keeps (List.ofFn g).prod V
def GroupProperty : Prop := ∀ (K : Type) [Field K] [CharZero K] (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω]
    [IsAlgClosure (RatFunc K) Ω] (m : ℕ) (y : Fin m → K),
    ∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : IsTopologicalGroup F) (_ : CompactSpace F)
      (_ : T2Space F) (_ : TotallyDisconnectedSpace F) (π : Geo K Ω →* F), Grp K y π
def FreenessStatement : Prop := ∀ (K : Type) [Field K] [CharZero K] (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω]
    [IsAlgClosure (RatFunc K) Ω] (m : ℕ) (y : Fin m → K)
    (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (π : Geo K Ω →* F),
    Cardinal.mk K ≤ Cardinal.continuum → Function.Injective y → Grp K y π →
    ∃ δ : Fin m → Geo K Ω, (∀ c : Fin m, ∃ O : ValuationSubring Ω, IsPlaceOverPoint K O (algebraMap K Ω (y c)) ∧
      Ine K O (δ c : Ω ≃ₐ[RatFunc K] Ω)) ∧ ProfiniteSurfaceGroupLocal.FreeAll (fun c : Fin m => π (δ c))
def MarkingTheorem : Prop := ∀ (K : Type) [Field K] [CharZero K] (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω]
    [IsAlgClosure (RatFunc K) Ω] (m : ℕ) (y : Fin m → K)
    (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (π : Geo K Ω →* F),
    Cardinal.mk K ≤ Cardinal.continuum → Function.Injective y → Grp K y π →
    ∃ (ζ : ℕ+ → Ω) (ν : Fin (m + 1) → Geo K Ω), Sys ζ ∧ AreCanonicalGenerators K y ζ ν ∧
      ProfiniteSurfaceGroupLocal.PreAll (g := 0) Fin.elim0 Fin.elim0 (fun c : Fin (m + 1) => π (ν c))
def LocalTheoremConverse (p : ℕ) [Fact p.Prime] : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (KK : Type) [Field KK] [Algebra (Qb p) KK] (ac : E →* RingAut KK),
    IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π → 1 ≤ n → 3 ≤ 2 * g + n →
    ProfiniteSurfaceGroupLocal.PreAll α β x → ProfiniteSurfaceGroupLocal.MkAll p π x → ProfiniteSurfaceGroupLocal.IsSemilinearTowerAction₂ p π ⊥ x g ac →
    (∀ U : Subgroup π.ker, ProfiniteSurfaceGroupLocal.IsOpenNormalInExtension p π U → ProfiniteSurfaceGroupLocal.QuotientIsMarkedExtension p π x U) ∧
    ∀ N : Subgroup π.ker, IsOpen (N : Set π.ker) → ∃ U ≤ N, ProfiniteSurfaceGroupLocal.IsOpenNormalInExtension p π U ∧ ProfiniteSurfaceGroupLocal.HypW p π x U
def Glue_Cut : Prop := ∀ (R : Type) [CommRing R] [Algebra ℂ R] (G : Type) [Group G] [Fintype G]
    (ρ : G →* (R ≃ₐ[ℂ] R)) (x : R) (D : Finset ℂ), CurveFundamentalGroupGenerators.Setup ρ x D → (∀ d ∈ D, ∀ d' ∈ D, d.re = d'.re → d = d') →
    ∃ (l : List ℂ) (g : ℂ → G) (s : ℂ → (R →ₐ[ℂ] ℂ)), l.Nodup ∧ (∀ d : ℂ, d ∈ l ↔ d ∈ D) ∧
      (∀ d ∈ D, CurveFundamentalGroupGenerators.Loop ρ x d (g d)) ∧ CurveFundamentalGroupGenerators.IsHolomorphicSectionModSubgroup ρ x (Subgroup.closure (g '' (D : Set ℂ))) (D : Set ℂ)ᶜ s ∧
      IsLargeCircleMonodromy ρ x (l.map g).prod
def LargeCircleInertiaAtInfinity : Prop := ∀ (L : Type) [Field L] [Algebra (RatFunc ℂ) L] [FiniteDimensional (RatFunc ℂ) L]
    [IsGalois (RatFunc ℂ) L] [Algebra ℂ L] [IsScalarTower ℂ (RatFunc ℂ) L]
    (R : Subalgebra ℂ L) (ρ : (L ≃ₐ[RatFunc ℂ] L) →* (R ≃ₐ[ℂ] R)) (x : R) (c : ℂ) (D : Finset ℂ)
    (g : L ≃ₐ[RatFunc ℂ] L), c ≠ 0 → (x : L) = c • algebraMap (RatFunc ℂ) L RatFunc.X →
    (∀ (h : L ≃ₐ[RatFunc ℂ] L) (f : R), (ρ h f : L) = h f) → (∀ z : L, ∃ a b : R, b ≠ 0 ∧ z * b = a) →
    CurveFundamentalGroupGenerators.Setup ρ x D → IsLargeCircleMonodromy ρ x g → ∃ V : Place ℂ L, LiesOverInfty V ∧ CurveFundamentalGroupGenerators.Keeps g V
def Hur_Cut : Prop := ∀ (ι G : Type) [Group G] (l l' : List ι) (g : ι → G), l.Nodup → l.Perm l' →
    ∃ g' : ι → G, (∀ i : ι, IsConj (g i) (g' i)) ∧ (l'.map g').prod = (l.map g).prod ∧
      Subgroup.closure (g' '' {i : ι | i ∈ l}) = Subgroup.closure (g '' {i : ι | i ∈ l})
def ComplexGeneratorTuple : Prop := ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] [Algebra (RatFunc ℂ) Ω] [IsScalarTower ℂ (RatFunc ℂ) Ω]
    [IsAlgClosure (RatFunc ℂ) Ω] (m : ℕ) (y : Fin m → ℂ), Function.Injective y →
    ∃ δ : Fin (m + 1) → Geo ℂ Ω, IsInertiaGeneratingTuple ℂ y δ
def ComplexQuotients : Prop := ∀ (Ω : Type) [Field Ω] [Algebra ℂ Ω] [Algebra (RatFunc ℂ) Ω] [IsScalarTower ℂ (RatFunc ℂ) Ω]
    [IsAlgClosure (RatFunc ℂ) Ω] (m : ℕ) (y : Fin m → ℂ), Function.Injective y → Quo ℂ Ω y
def Dn_Cut : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω]
    [IsAlgClosure (RatFunc K) Ω] (m : ℕ) (y : Fin m → K)
    (Ω0 : Subfield Ω) (T : Finset (Geo K Ω)), IsAlgClosed Ω0 → algebraMap (RatFunc K) Ω RatFunc.X ∈ Ω0 →
    (∀ c : Fin m, algebraMap K Ω (y c) ∈ Ω0) →
    (∀ V : Subgroup (Geo K Ω), Adm K y V → Subgroup.closure (T : Set (Geo K Ω)) ⊔ V = ⊤) →
    ∀ V : Subgroup (Geo K Ω), Adm K y V → ∀ γ : Geo K Ω, (∀ z ∈ Ω0, (γ : Ω ≃ₐ[RatFunc K] Ω) z = z) → γ ∈ V
def Emb_Cut : Prop := ∀ (K : Type) [Field K] [CharZero K], Cardinal.mk K ≤ Cardinal.continuum → Nonempty (K →+* ℂ)
def Res_Cut : Prop := ∀ (k : Type) [Field k] [CharZero k] (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω]
    [IsAlgClosure (RatFunc k) Ω] (ι : Kb k →+* Ω)
    (K : Type) [Field K] [Algebra k K] (Ω' : Type) [Field Ω'] [Algebra K Ω'] [Algebra (RatFunc K) Ω'] [IsScalarTower K (RatFunc K) Ω']
    [IsAlgClosure (RatFunc K) Ω'] (ι' : Kb k →+* Ω'), IsEmbeddingOverBase k ι → IsEmbeddingOverBase K ι' →
    ∃ (J : Ω →+* Ω') (res : (Ω' ≃ₐ[RatFunc K] Ω') →* (Ω ≃ₐ[RatFunc k] Ω)), IsRestrictionAlongEmbedding ι ι' J res ∧ RestrictionRespectsInertia ι ι' J res
def Nu_Cut : Prop := ∀ (K : Type) [Field K] [CharZero K] (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω]
    [IsAlgClosure (RatFunc K) Ω] (m : ℕ) (y : Fin m → K)
    (δ : Fin (m + 1) → Geo K Ω), Function.Injective y → IsInertiaGeneratingTuple K y δ →
    ∃ (ζ : ℕ+ → Ω) (ν : Fin (m + 1) → Geo K Ω), Sys ζ ∧ IsInertiaGeneratingTuple K y ν ∧ AreCanonicalGenerators K y ζ ν
def GeneratorsAndQuotients : Prop := ∀ (K : Type) [Field K] [CharZero K] (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω]
    [IsAlgClosure (RatFunc K) Ω] (m : ℕ) (y : Fin m → K),
    Cardinal.mk K ≤ Cardinal.continuum → Function.Injective y →
    (∃ δ : Fin (m + 1) → Geo K Ω, IsInertiaGeneratingTuple K y δ) ∧ Quo K Ω y
def Cnt_Cut : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (m : ℕ) (e : Fin m → F),
    (Subgroup.closure (Set.range e)).topologicalClosure = ⊤ →
    (∀ (G : Type) [Group G] [Finite G] (g : Fin m → G), Subgroup.closure (Set.range g) = ⊤ →
      ∃ q : F →* G, IsLocallyConstant q ∧ Function.Surjective q) → ProfiniteSurfaceGroupLocal.FreeAll e
variable (p : ℕ) [Fact p.Prime]
def ProPTowerIsCurveTower : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (KK : Type) [Field KK] [Algebra (Qb p) KK] (ac : E →* RingAut KK),
    IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π → ProP p π.ker → MarkSys p α β x →
    (∀ e : E, ProfiniteSurfaceGroupLocal.PreservesCuspClasses₂ x (MulAut.conjNormal e)) → ProfiniteSurfaceGroupLocal.IsSemilinearTowerAction₂ p π ⊥ x g ac → CrossedProductExtension.IsCurveE p π.ker.subtype π x g
end
end AbsoluteGrothendieck.PuncturedLineGroup
