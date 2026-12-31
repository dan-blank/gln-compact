import Mathlib
import AnabelianGeometry.Foundations.Statements.FunctionFieldReconstruction.FixedFieldStatements
import AnabelianGeometry.Foundations.AutomorphicForms.ModularFunctions.FiniteIndex

noncomputable section

namespace PadicSections
namespace G
namespace CharactersAndValuations

open Classical Finset

abbrev Z2 : Type := ZMod 2

def AlgebraicClosurePlace : Type := {u : ValuationSubring (HE.Cl ℚ) // u ≠ ⊤} ⊕ {c : HE.GK ℚ // TwoAdicTraceWeights.IsComplexConjugation₇ c}

def AlgebraicClosurePlace.Fn (v : AlgebraicClosurePlace) : Prop := v.isLeft = true

def SO (W : Subgroup (HE.GK ℚ)) : AlgebraicClosurePlace → AlgebraicClosurePlace → Prop
  | .inl u, .inl u' => ∃ g ∈ W, HE.act g u.1 = u'.1
  | .inr c, .inr c' => ∃ g ∈ W, g * c.1 * g⁻¹ = c'.1
  | _, _ => False

def D (W : Subgroup (HE.GK ℚ)) (v : AlgebraicClosurePlace) : Subgroup W :=
  Subgroup.closure {g : W | match v with
    | .inl u => HE.act g.1 u.1 = u.1
    | .inr c => g.1 = c.1}

def InertiaSet₂ (W : Subgroup (HE.GK ℚ)) (v : AlgebraicClosurePlace) : Set (D W v) :=
  {g | match v with
    | .inl u => HE.InertAt g.1.1 u.1
    | .inr _ => g = 1}

def dd {H : Type} [Group H] (f : H → Z2) : H → H → Z2 := fun g h => f g + f h + f (g * h)

def cup {H : Type} (α β : H → Z2) : H → H → Z2 := fun g h => α g * β h

def IsLocallyConstantTwoCocycle (H : Type) [Group H] [TopologicalSpace H] (κ : H → H → Z2) : Prop :=
  IsLocallyConstant (Function.uncurry κ) ∧ ∀ g h k, κ h k + κ g (h * k) = κ (g * h) k + κ g h

def IsLocallyConstantCoboundary₂ (H : Type) [Group H] [TopologicalSpace H] (κ : H → H → Z2) : Prop :=
  ∃ f : H → Z2, IsLocallyConstant f ∧ κ = dd f

def ModTwoCharacters (H : Type) [Group H] [TopologicalSpace H] : Submodule Z2 (H → Z2) :=
  Submodule.span Z2 {f | IsLocallyConstant f ∧ ∀ g h, f (g * h) = f g + f h}

def OffOrbits (W : Subgroup (HE.GK ℚ)) (S : Finset AlgebraicClosurePlace) (v : AlgebraicClosurePlace) : Prop := ∀ v' ∈ S, ¬ SO W v' v

def UnramifiedOffOrbitsKernel (W : Subgroup (HE.GK ℚ)) (S : Finset AlgebraicClosurePlace) : Subgroup W :=
  ⨅ (U : Subgroup W) (_ : U.Normal ∧ IsOpen (U : Set W) ∧ (∃ m : ℕ, U.index = 2 ^ m) ∧
    ∀ v, OffOrbits W S v → v.Fn → ∀ g ∈ InertiaSet₂ W v, (g : W) ∈ U), U

end CharactersAndValuations
end G
end PadicSections

namespace PadicSections
namespace G
namespace RealQuadraticModularity

open Classical Finset NumberField
open scoped commutatorElement

abbrev Fx (W : Subgroup (HE.GK ℚ)) : IntermediateField ℚ (HE.Cl ℚ) := IntermediateField.fixedField W

abbrev Qb : Type := ↥(algebraicClosure ℚ ℂ)

def pu (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (u : ValuationSubring (HE.Cl ℚ)) :
    Ideal (𝓞 (Fx W)) :=
  Ideal.span {x | u.valuation (((x : Fx W) : HE.Cl ℚ)) < 1}

def IsFrobeniusAtValuationSubring (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (g : HE.GK ℚ) (u : ValuationSubring (HE.Cl ℚ)) :
    Prop :=
  u ≠ ⊤ ∧ (∀ a, g a ∈ u ↔ a ∈ u) ∧ ∀ a ∈ u, u.valuation (g a - a ^ Ideal.absNorm (pu W u)) < 1

def IsMultiplicativeSystem (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (N : ℕ) (x : Ideal (𝓞 (Fx W)) → Qb) : Prop :=
  x ⊤ = 1 ∧ (∀ 𝔫, ¬ IsCoprime 𝔫 (Ideal.span {(N : 𝓞 (Fx W))}) → x 𝔫 = 0) ∧
    ∀ 𝔭 𝔫 : Ideal (𝓞 (Fx W)), 𝔭.IsMaximal → (N : 𝓞 (Fx W)) ∉ 𝔭 →
      ‖((x 𝔭 : Qb) : ℂ)‖ ≤ (Ideal.absNorm 𝔭 : ℝ) + 1 ∧ (¬ 𝔭 ∣ 𝔫 → x (𝔭 * 𝔫) = x 𝔭 * x 𝔫) ∧
        x 𝔭 * x (𝔭 * 𝔫) = x (𝔭 ^ 2 * 𝔫) + (Ideal.absNorm 𝔭 : Qb) * x 𝔫

def sr (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (x : Ideal (𝓞 (Fx W)) → Qb)
    (k : HilbertQuasimodularForms.T (Fx W) → ℕ) (𝔞 : Ideal (𝓞 (Fx W))) (n : ℕ) (ν : 𝓞 (Fx W)) : ℂ :=
  if HilbertQuasimodularForms.Pos ν ∧ ν ∈ 𝔞 ∧ (n : 𝓞 (Fx W)) ∣ ν - 1 then
    ((x (Ideal.span {ν} / 𝔞) : Qb) : ℂ) * ∏ τ : HilbertQuasimodularForms.T (Fx W), ((τ (ν : Fx W) : ℝ) : ℂ) ^ k τ
  else 0

def EigensystemSetClause (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (N : ℕ) (M : Ideal (𝓞 (Fx W)) → ℕ) (d : ℕ)
    (Y : Finset (Ideal (𝓞 (Fx W)) → Qb)) : Prop :=
  ∀ x ∈ Y, IsMultiplicativeSystem W N x ∧ (∀ σ : Qb ≃+* Qb, ⇑σ ∘ x ∈ Y) ∧
    (∀ 𝔫, IsIntegral ℤ ((Ideal.absNorm 𝔫 : Qb) ^ d * x 𝔫)) ∧
    ∃ k : HilbertQuasimodularForms.T (Fx W) → ℕ, (∀ τ, k τ ≤ d) ∧ ∀ 𝔞 : Ideal (𝓞 (Fx W)), 𝔞 ≠ ⊥ →
      ∀ n ∈ ({1, N} : Finset ℕ),
        HilbertQuasimodularForms.IsHilbertModular (HilbertQuasimodularForms.Γ (Fx W) (M 𝔞)) (fun τ => 2 + 2 * (k τ : ℤ)) (HilbertQuasimodularForms.ev (sr W x k 𝔞 n))

inductive RealQuadraticChain : Subgroup (HE.GK ℚ) → Subgroup (HE.GK ℚ) → Prop
  | refl (W : Subgroup (HE.GK ℚ)) : RealQuadraticChain W W
  | step {W W' W'' : Subgroup (HE.GK ℚ)} : RealQuadraticChain W W' → W'' ≤ W' → W''.relIndex W' = 2 → TwoAdicTraceWeights.IsOpenContainingConjugations W'' →
      RealQuadraticChain W W''

def NP (W : Subgroup (HE.GK ℚ)) (S : Set (ValuationSubring ℚ)) (r : W →* GL (Fin 2) ℤ_[2]) : Prop :=
  TwoAdicTraceWeights.IsOpenContainingConjugations W ∧ S.Finite ∧ Continuous r ∧ (∀ g, TwoAdicTraceWeights.M2 (r g) ∧ TwoAdicTraceWeights.IsCyclotomicDeterminant g.1 (r g)) ∧
  (∀ (g : W) (u : ValuationSubring (HE.Cl ℚ)), TwoAdicTowerPoints.IsOddPlace u → HE.InertAt g.1 u →
    (r g).1.trace ^ 2 = 4 ∧ (UnramifiedTowerFamily.Off S u → r g = 1)) ∧
  (∃ (g : W) (u : ValuationSubring (HE.Cl ℚ)), TwoAdicTowerPoints.IsOddPlace u ∧ HE.InertAt g.1 u ∧ r g ^ 2 ≠ 1) ∧
  ∀ (p f : ℕ) (g : W) (u : ValuationSubring (HE.Cl ℚ)), p.Prime → 1 ≤ f → UnramifiedTowerFamily.Off S u →
    HE.Fr p g.1 u f → ∃ a : ℤ, (r g).1.trace = (a : ℤ_[2]) ∧ a ^ 2 ≤ 4 * (p : ℤ) ^ f

end RealQuadraticModularity
end G
end PadicSections
