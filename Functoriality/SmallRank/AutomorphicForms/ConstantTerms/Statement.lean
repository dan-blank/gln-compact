import Functoriality.SmallRank.AutomorphicForms.ConstantTerms.Defs
import Functoriality.SmallRank.Analysis.ExponentialPolynomials.Statement

namespace CellEstimates.MirabolicSeriesAndConstantTerms
open Matrix MeasureTheory Filter Topology

noncomputable def ex (n : ℕ) : ℝ := 1 + ((n : ℝ) + 1) / 2

def ee (n : ℕ) (A : Type) [CommRing A] : Fin (n + 1) → A := Pi.single (Fin.last n) 1

def glAlgebraMap {n : ℕ} {F : Type} [Field F] (A : Type) [CommRing A] [Algebra F A] :
    GL (Fin n) F →* GL (Fin n) A := GeneralLinearGroup.map (algebraMap F A)

noncomputable def unipotentGenericCharacter {n : ℕ} {A : Type} [CommRing A] (ψ₀ : A → ℂ) (u : GL (Fin (n + 1)) A) : ℂ :=
  ψ₀ (∑ i : Fin n, u i.castSucc i.succ)

def Cos (n : ℕ) (F : Type) [Field F] (r : Fin (n + 1) → F) : Type :=
  {y : Quotient (QuotientGroup.rightRel (NN (n + 1) F)) // ee n F ᵥ* (y.out : Matrix _ _ F) = r}

def RationalUnitriangularSubgroup (n : ℕ) (F 𝔸 : Type) [Field F] [CommRing 𝔸] [Algebra F 𝔸] : Subgroup (NN n 𝔸) :=
  ((NN n F).map (glAlgebraMap 𝔸)).subgroupOf (NN n 𝔸)

def IsPsi (F : Type) {𝔸 : Type} [Field F] [CommRing 𝔸] [Algebra F 𝔸] [TopologicalSpace 𝔸]
    (ψ₀ : AddChar 𝔸 ℂ) : Prop :=
  ψ₀ ≠ 1 ∧ Continuous ψ₀ ∧ (∀ x, ‖ψ₀ x‖ = 1) ∧ ∀ x : F, ψ₀ (algebraMap F 𝔸 x) = 1

def IsQuot (n : ℕ) (F 𝔸 : Type) [Field F] [CommRing 𝔸] [Algebra F 𝔸] [TopologicalSpace 𝔸]
    [MeasurableSpace (NN n 𝔸)] (ν : Measure (NN n 𝔸)) (D : Set (NN n 𝔸)) : Prop :=
  ν.IsMulLeftInvariant ∧ ν.IsMulRightInvariant ∧ IsFundamentalDomain (RationalUnitriangularSubgroup n F 𝔸) D ν ∧ ν D = 1 ∧
    ∃ K, IsCompact K ∧ D ⊆ K

def MirabolicSeriesWhittakerCoefficient : Prop :=
  ∀ (F 𝔸 : Type) [Field F] [Countable F] [CommRing 𝔸] [Algebra F 𝔸] [TopologicalSpace 𝔸]
    [IsTopologicalRing 𝔸] [SecondCountableTopology 𝔸] (ψ₀ : AddChar 𝔸 ℂ), IsPsi F ψ₀ →
  ∀ (n : ℕ) [MeasurableSpace (NN (n + 1) 𝔸)] [BorelSpace (NN (n + 1) 𝔸)]
    (ν : Measure (NN (n + 1) 𝔸)) (D : Set (NN (n + 1) 𝔸)), IsQuot (n + 1) F 𝔸 ν D →
  ∀ V : GL (Fin (n + 1)) 𝔸 → ℂ, (∀ υ ∈ NN (n + 1) 𝔸, ∀ a, V (υ * a) = unipotentGenericCharacter ψ₀ υ * V a) →
    (∀ a : GL (Fin (n + 1)) F, Continuous fun υ : NN (n + 1) 𝔸 => V (glAlgebraMap 𝔸 a * υ)) →
    (∀ υ : NN (n + 1) 𝔸, Summable fun y : Cos n F (ee n F) => ‖V (glAlgebraMap 𝔸 y.1.out * υ)‖) →
    (∃ B : ℝ, ∀ υ ∈ D, ∑' y : Cos n F (ee n F), ‖V (glAlgebraMap 𝔸 y.1.out * υ)‖ ≤ B) →
    ∫ υ in D, (∑' y : Cos n F (ee n F), V (glAlgebraMap 𝔸 y.1.out * υ)) * (unipotentGenericCharacter ψ₀ υ.1)⁻¹ ∂ν = V 1

structure Obj (n : ℕ) (R Af G X : Type) [CommRing R] [CommRing Af] [Group G] [AddCommGroup X]
    [Module ℂ X] where
  ψ₀ : AddChar (R × Af) ℂ
  m : GL (Fin (n + 1)) R →* G
  Pi : GL (Fin (n + 1)) Af →* Module.End ℂ X
  Lam : X →ₗ[ℂ] ℂ
  w : G → ℂ
  k : ℝ → ℂ
  aR : Rˣ →* ℝ
  af : Afˣ →* ℝ
  C : (Fin (n + 1) → R) → G → X → ℝ → ℂ

section
variable {n : ℕ} {R Af G X : Type} [CommRing R] [CommRing Af] [Group G] [AddCommGroup X]
  [Module ℂ X] (F : Type) [Field F] [Algebra F R] [Algebra F Af] (o : Obj n R Af G X)

def Obj.detAbsPlaces (a : GL (Fin (n + 1)) R) : ℝ := o.aR (GeneralLinearGroup.det a)
def Obj.detAbsAwayFromPlaces (a : GL (Fin (n + 1)) Af) : ℝ := o.af (GeneralLinearGroup.det a)

noncomputable def Obj.term (a : GL (Fin (n + 1)) F) (g : G) (ξ : X) (u : ℝ) : ℂ :=
  o.w (o.m (glAlgebraMap R a) * g) * ((o.detAbsAwayFromPlaces (glAlgebraMap Af a) ^ ex n : ℝ) : ℂ) * o.k (u * o.detAbsAwayFromPlaces (glAlgebraMap Af a)) *
    o.Lam (o.Pi (glAlgebraMap Af a) ξ)

noncomputable def Obj.c (r : Fin (n + 1) → F) (g : G) (ξ : X) (u : ℝ) : ℂ :=
  ∑' y : Cos n F r, o.term F y.1.out g ξ u

def cR : GL (Fin (n + 1)) (R × Af) →* GL (Fin (n + 1)) R := GeneralLinearGroup.map (RingHom.fst R Af)
def cf : GL (Fin (n + 1)) (R × Af) →* GL (Fin (n + 1)) Af := GeneralLinearGroup.map (RingHom.snd R Af)

noncomputable def Obj.Psi (g₀ : G) (u₀ : ℝ) (ξ : X) (a : GL (Fin (n + 1)) (R × Af)) : ℂ :=
  ((o.detAbsPlaces (cR a) ^ (-ex n) : ℝ) : ℂ) *
    o.C (ee n R ᵥ* ((cR a)⁻¹ : GL _ R).1) (o.m (cR a) * g₀) (o.Pi (cf a) ξ) (u₀ * (o.detAbsPlaces (cR a))⁻¹)
end

end CellEstimates.MirabolicSeriesAndConstantTerms
