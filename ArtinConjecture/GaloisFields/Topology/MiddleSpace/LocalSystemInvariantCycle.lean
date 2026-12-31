import Mathlib
import ArtinConjecture.GaloisFields.Topology.MiddleSpace.TriangulationCover

set_option autoImplicit false

noncomputable section
open Matrix NumberField IsDedekindDomain TensorProduct
open scoped Classical
namespace ArtinGalois.LocalSystemInvariantCycle
open ArtinGalois.HermitianSpaceCohomology ArtinGalois.MiddleSpaceCells ArtinGalois.MiddleSpaceTriangulation ArtinGalois.TSpace ArtinGalois.KernelFactor
open ArtinGalois.MiddleSpace (Inert)

variable {K : Type} [Field K] [NumberField K] {p : ℕ} {B : Base K p} {N : ℕ}

def mv (γ : GL (Fin (N + 1)) K) (Λ : Lat K (N + 1)) : Lat K (N + 1) := Λ.map ((Matrix.toLin' γ.1).restrictScalars (𝓞 K))

def Edge (q : Inert B.X) (Λ₀ Λ₁ : Lat K (N + 1)) : Prop :=
  ColAt B N q Λ₀ 0 ∧ ColAt B N q Λ₁ 1 ∧ Λ₁ ≤ Λ₀ ∧ ∀ w, w ≠ q.v → Agree w Λ₀ Λ₁

variable (B N) in
structure InertLocalDatum (R : Type) [CommRing R] (q : Inert B.X) where
  Ω : Type
  [ag : AddCommGroup Ω]
  [md : Module R Ω]
  ω : GL (Fin (N + 1)) K → Module.End R Ω
  good : ℕ
  can : Lat K (N + 1) → Ω

attribute [instance] InertLocalDatum.ag InertLocalDatum.md

namespace InertLocalDatum
variable {R : Type} [CommRing R] {q : Inert B.X} (W : InertLocalDatum B N R q)

def Nbr (Λ' Λ : Lat K (N + 1)) : Prop := if W.good = 0 then Edge q Λ Λ' else Edge q Λ' Λ

def endOf (c : Cell B N) : Lat K (N + 1) := if W.good = 0 then c.hi else c.lo

structure Ok (Cg : Subgroup Kˣ) : Prop where
  good_lt : W.good < 2
  one : W.ω 1 = 1
  mul : ∀ γ ∈ GG (B := B) (N := N) Cg, ∀ δ ∈ GG (B := B) (N := N) Cg, W.ω (γ * δ) = W.ω γ * W.ω δ
  loc : ∀ Λ Λ', Agree q.v Λ Λ' → W.can Λ = W.can Λ'
  equiv : ∀ γ ∈ GG (B := B) (N := N) Cg, ∀ Λ, ColAt B N q Λ W.good → W.ω γ (W.can Λ) = W.can (mv γ Λ)
  fin : ∀ Λ', ColAt B N q Λ' (1 - W.good) → {Λ | W.Nbr Λ' Λ}.Finite
  sum : ∀ Λ', ColAt B N q Λ' (1 - W.good) → ∑ᶠ Λ ∈ {Λ | W.Nbr Λ' Λ}, W.can Λ = 0
end InertLocalDatum


section Tri2
variable {C : Type} [Group C] {Cl : Type} [MulAction C Cl] {Xc : EquivariantCellComplex C Cl} {𝒰 : Subgroup (LocalGeneralLinearProduct₂ B N)} {Cg : Subgroup Kˣ}
  {k : B.S → ℕ}

def CarriesZ (dat : Cl → Cell B N) (L : ∀ σ, (Fin (Xc.dim σ + 1) → ℝ) → ((dat σ).E → Set.Icc (0 : ℝ) 1) × DetOneMajorants B N)
    (γ : GL (Fin (N + 1)) K) (u : LocalGeneralLinearProduct₂ B (N + 1)) (τ σ : Cl) : Prop :=
  ∀ x ∈ stdSimplex ℝ (Fin (Xc.dim τ + 1)), ∃ y ∈ stdSimplex ℝ (Fin (Xc.dim σ + 1)), ∃ a : Raw B N,
    Moved γ u ⟨dat τ, L τ x⟩ a ∧ Glue a ⟨dat σ, L σ y⟩

structure IsZTri2 (C : Type) [Group C] {Cl : Type} [MulAction C Cl] (Xc : EquivariantCellComplex C Cl) (ofC : C → GL (Fin (N + 1)) K)
    (Cg : Subgroup Kˣ) (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B N)) (k : B.S → ℕ) (Q₀ : Finset (PlaceOfField K)) (good₂ : PlaceOfField K → ℕ)
    (real : Cl → Set (Z 𝒰 Cg k)) (dat : Cl → Cell B N) (chart : ∀ σ, (Fin (Xc.dim σ + 1) → ℝ) → Z 𝒰 Cg k)
    (or : Cl → ℤ) : Prop extends IsZTri (B := B) (N := N) C Xc ofC Cg 𝒰 k Q₀ good₂ real dat chart or where
  top_E : ∀ σ, Xc.dim σ = Q₀.card + B.Cx.card * ((N + 1) ^ 2 - 1) → (dat σ).E = Q₀
  facet_E : ∀ τ σ, Xc.face τ σ → Xc.dim σ = Q₀.card + B.Cx.card * ((N + 1) ^ 2 - 1) → Xc.dim τ + 1 = Xc.dim σ →
    ∀ w ∈ Q₀, ∀ w' ∈ Q₀, w ≠ w' → w ∉ (dat τ).E → w' ∈ (dat τ).E
  inner : ∀ τ, Xc.dim τ + 1 = Q₀.card + B.Cx.card * ((N + 1) ^ 2 - 1) → (dat τ).E = Q₀ →
    (∃ σ, Xc.face τ σ ∧ Xc.dim σ = Xc.dim τ + 1) →
    ∃ σ σ', σ ≠ σ' ∧ {s | Xc.face τ s ∧ Xc.dim s = Xc.dim τ + 1} = {σ, σ'}
  star : ∀ L : ∀ σ, (Fin (Xc.dim σ + 1) → ℝ) → ((dat σ).E → Set.Icc (0 : ℝ) 1) × DetOneMajorants B N,
    (∀ σ, ArtinGalois.KernelFactor.IsLiftZ dat chart σ (L σ)) →
    ∀ τ (q : Inert B.X) (col : ℕ), q.v ∈ Q₀ → Xc.dim τ + 1 = Q₀.card + B.Cx.card * ((N + 1) ^ 2 - 1) →
    q.v ∉ (dat τ).E → (∀ w ∈ Q₀, w ≠ q.v → w ∈ (dat τ).E) → (∃ s, Xc.face τ s ∧ Xc.dim s = Xc.dim τ + 1) →
    ColAt B N q (dat τ).hi col →
    ∃ e : {s // Xc.face τ s ∧ Xc.dim s = Xc.dim τ + 1 ∧ q.v ∈ (dat s).E} ≃
        {Λ : Lat K (N + 1) // if col = 0 then Edge q (dat τ).hi Λ else Edge q Λ (dat τ).hi},
      ∀ s γ u, γ ∈ U B.X (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) K) → γ.1.det = 1 → u ∈ U1 𝒰 Cg k →
        CarriesZ (Xc := Xc) dat L γ u τ s.1 →
        Agree q.v (mv γ⁻¹ (if col = 0 then (dat s.1).lo else (dat s.1).hi)) (e s).1 ∧
        Agree q.v (mv γ⁻¹ (if col = 0 then (dat s.1).hi else (dat s.1).lo)) (dat τ).hi ∧
        ∀ w ∈ Q₀, w ≠ q.v → Agree w (mv γ⁻¹ (dat s.1).lo) (dat τ).lo ∧ Agree w (mv γ⁻¹ (dat s.1).hi) (dat τ).hi

end Tri2

variable (B N) in
structure LocalSystemCycleData (R : Type) [CommRing R] where
  C : Type
  [grp : Group C]
  Cl : Type
  [act : MulAction C Cl]
  Xc : EquivariantCellComplex C Cl
  ofC : C → GL (Fin (N + 1)) K
  Cg : Subgroup Kˣ
  𝒰 : Subgroup (LocalGeneralLinearProduct₂ B N)
  k : B.S → ℕ
  ι : Type
  pl : ι → Inert B.X
  Qo : Finset ι
  placeInjOn : ∀ q ∈ Qo, ∀ q' ∈ Qo, (pl q).v = (pl q').v → q = q'
  good₂ : PlaceOfField K → ℕ
  real : Cl → Set (Z 𝒰 Cg k)
  dat : Cl → Cell B N
  chart : ∀ σ, (Fin (Xc.dim σ + 1) → ℝ) → Z 𝒰 Cg k
  or : Cl → ℤ
  isZ : IsZTri2 C Xc ofC Cg 𝒰 k (Qo.image fun q => (pl q).v) good₂ real dat chart or
  Zc : Cov C Xc (fun g => Matrix.GeneralLinearGroup.det (ofC g)) 𝒰 Cg k (Qo.image fun q => (pl q).v) good₂
  covOf : CovOf dat chart Zc
  W₁ : ∀ q : Qo, InertLocalDatum B N R (pl q)
  W₂ : ∀ q : Qo, InertLocalDatum B N R (pl q)
  ok₁ : ∀ q, (W₁ q).Ok Cg
  ok₂ : ∀ q, (W₂ q).Ok Cg
  col₁ : ∀ q : Qo, (W₁ q).good = 1 - good₂ (pl q).v
  col₂ : ∀ q : Qo, (W₂ q).good = good₂ (pl q).v

attribute [instance] LocalSystemCycleData.grp LocalSystemCycleData.act

namespace LocalSystemCycleData
variable {R : Type} [CommRing R] (T : LocalSystemCycleData B N R)

abbrev Fib : Type := ⨂[R] q : T.Qo, ((T.W₁ q).Ω ⊗[R] (T.W₂ q).Ω)

def lab (c : Cell B N) : T.Fib := ⨂ₜ[R] q, (T.W₁ q).can ((T.W₁ q).endOf c) ⊗ₜ[R] (T.W₂ q).can ((T.W₂ q).endOf c)

def P₀ : Finset (PlaceOfField K) := T.Qo.image fun q => (T.pl q).v

def MiddleSpaceDim : ℕ := T.P₀.card + B.Cx.card * ((N + 1) ^ 2 - 1)


def Φ (F : EquivariantLocalSystem T.Xc R T.Fib) : Fn F.toSys := fun σ =>
  if T.Xc.dim σ = T.MiddleSpaceDim then T.or σ • T.lab (T.Zc.dat (T.Zc.rep σ)) else 0

end LocalSystemCycleData
