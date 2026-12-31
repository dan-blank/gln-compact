import Mathlib
import AnabelianGeometry.Foundations.Algebra.PowerSeriesCharts.Generators
import AnabelianGeometry.Foundations.Valuations.ReesIzumi.Statement

noncomputable section

namespace PadicSections
namespace G
namespace MarkedProTwoPresentation

open IsLocalRing Finset
open Classical
open scoped commutatorElement

def ValuationAtLeast {O R O' : Type} [CommRing O] [CommRing R] [CommRing O'] [Algebra O R] [Algebra O O']
    (ξ : R →ₐ[O] O') (t : R) (p q : ℕ) : Prop := (2 : O') ^ p ∣ ξ t ^ q

def Cv : Prop := ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R],
  IsAdicComplete (maximalIdeal R) R → ∀ J : ℕ → Ideal R, Antitone J → ⨅ n, J n = ⊥ →
    ∀ m, ∃ n, J n ≤ maximalIdeal R ^ m

def Og : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], IsCompleteUnramifiedTwoAdicDVR O → ∀ (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] [Module.Finite O O'] [CharZero O'] (P : ℕ) (L : Submodule O (Fin P → O')) (t : Fin P → L) (n ℓ : ℕ),
  Module.length O (L ⧸ (Submodule.pi Set.univ
      (fun _ : Fin P => (Ideal.span {(2 : O') ^ (2 * n + 1)}).restrictScalars O)).comap L.subtype) ≤
    ((ℓ * n : ℕ) : ℕ∞) → 1 ≤ n →
  (2 : O') ^ (n * (P - ℓ)) ∣ (Matrix.of fun i j => ((t j : Fin P → O') i)).det

def C1 : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], IsCompleteUnramifiedTwoAdicDVR O → ∀ (σ : Type) [Fintype σ] (Q : Ideal (PS σ O)) (D b : ℕ) (c C : ℝ)
  (x : PS σ O ⧸ Q →ₐ[O] O), Q.IsPrime → ringKrullDim (PS σ O ⧸ Q) ≤ ((1 + D : ℕ) : WithBot ℕ∞) →
  1 ≤ D → 1 ≤ b → 0 < c → ∃ c' > (0 : ℝ), ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    ∀ (O'' : Type) [CommRing O''] [IsDomain O''] [IsDiscreteValuationRing O''] [Algebra O O'']
      [Module.Finite O O''] [CharZero O''] (P : ℕ) (ξ : Fin P → (PS σ O ⧸ Q →ₐ[O] O''))
      (t : Fin P → PS σ O ⧸ Q) (ω : ℕ), c * (d : ℝ) ^ D ≤ P →
      (∀ π i, ValuationAtLeast (ξ π) (Ideal.Quotient.mk Q (MvPowerSeries.X i)) 1 b) →
      (ω : ℝ) ≤ C * (d : ℝ) ^ (D + 1) * Real.log d →
      ¬ (2 : O'') ^ ω ∣ (Matrix.of fun π j => ξ π (t j)).det →
      ∀ k : ℕ, (k : ℝ) ≤ c' * d / Real.log d ^ D →
        ∃ pr : (Fin P → O'') →ₗ[O] FractionRing O, ∀ u, ∃ z : O,
          pr (fun π => ξ π u) = algebraMap O (FractionRing O) (x u + 2 ^ k * z)

end MarkedProTwoPresentation
end G
end PadicSections

namespace PadicSections
namespace G
namespace RealQuadraticModularity

open Classical Finset NumberField
open scoped commutatorElement
def S0 : Prop := ∀ (W : Subgroup (HE.GK ℚ)) (S : Set (ValuationSubring ℚ)) (r : W →* GL (Fin 2) ℤ_[2]),
  NP W S r → ∃ (W' : Subgroup (HE.GK ℚ)) (h : W' ≤ W) (_ : NumberField (Fx W'))
    (St : Finset (Ideal (𝓞 (Fx W')))), RealQuadraticChain W W' ∧ AreOddMaximalIdeals W' St ∧ Even (Module.finrank ℚ (Fx W')) ∧
    Even #St ∧ Lc W' (RingHom.id ℤ_[2]) St (r.comp (Subgroup.inclusion h))

def UnramifiedOffSetKernel (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (St : Finset (Ideal (𝓞 (Fx W)))) : Subgroup W :=
  ⨅ (U : Subgroup W) (_ : U.Normal ∧ IsOpen (U : Set W) ∧ (∃ m : ℕ, U.index = 2 ^ m) ∧
    ∀ u, TwoAdicTowerPoints.IsOddPlace u → pu W u ∉ St → ∀ g : W, HE.InertAt g.1 u → g ∈ U), U

instance Subgroup_normal_instance (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (St : Finset (Ideal (𝓞 (Fx W)))) :
    (UnramifiedOffSetKernel W St).Normal :=
  Subgroup.normal_iInf_normal fun _ => Subgroup.normal_iInf_normal fun h => h.1

def LocalDataAtPlaces (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (St : Finset (Ideal (𝓞 (Fx W)))) {a y : ℕ}
    (ν : ℕ) {Φ : Type} [Group Φ] [TopologicalSpace Φ]
    (x : MarkedProTwoPresentation.MarkedGeneratorIndex a (Module.finrank ℚ (Fx W)) #St → Φ)
    (e : Φ → MarkedProTwoPresentation.MarkedGeneratorIndex a (Module.finrank ℚ (Fx W)) #St → MarkedProTwoPresentation.Z2)
    (q : Φ → MarkedProTwoPresentation.MarkedGeneratorIndex a (Module.finrank ℚ (Fx W)) #St → MarkedProTwoPresentation.MarkedGeneratorIndex a (Module.finrank ℚ (Fx W)) #St → MarkedProTwoPresentation.Z2)
    (r : Fin y → Φ) (I : Finset (Fin (Module.finrank ℚ (Fx W)))) (π : Φ →* W ⧸ UnramifiedOffSetKernel W St)
    (g : MarkedProTwoPresentation.MarkedGeneratorIndex a (Module.finrank ℚ (Fx W)) #St → W) : Prop :=
  IsPresented 2 Φ x ∅ ∧ MarkedProTwoPresentation.IsModTwoMarking x e q ∧ MarkedProTwoPresentation.LR (AlgebraicClosure (ZMod 2)) e q r I ν ∧
    40 * (y + 1) ≤ ν ∧ a + #St ≤ y + 1 ∧ Continuous π ∧ Function.Surjective π ∧
    (∀ i, π (x i) = (g i : W ⧸ UnramifiedOffSetKernel W St)) ∧ (∀ j, π (r j) = 1) ∧ (∀ i, TwoAdicTraceWeights.IsComplexConjugation₇ (g (MarkedProTwoPresentation.ci i)).1) ∧
    ∀ v, ∃ u, pu W u ∈ St ∧ IsFrobeniusAtValuationSubring W (g (MarkedProTwoPresentation.ph v)).1 u ∧ HE.InertAt (g (MarkedProTwoPresentation.ta v)).1 u

def LA : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (St : Finset (Ideal (𝓞 (Fx W)))),
  TwoAdicTraceWeights.IsOpenContainingConjugations W → AreOddMaximalIdeals W St →
  ∃ (W' : Subgroup (HE.GK ℚ)) (_ : NumberField (Fx W')) (St' : Finset (Ideal (𝓞 (Fx W')))),
    RealQuadraticChain W W' ∧ (∀ 𝔮', 𝔮' ∈ St' ↔ ∃ u, u ≠ ⊤ ∧ pu W u ∈ St ∧ pu W' u = 𝔮') ∧ #St' = #St ∧
    ∃ (a y ν : ℕ) (Φ : Type) (_ : Group Φ) (_ : TopologicalSpace Φ)
      (x : MarkedProTwoPresentation.MarkedGeneratorIndex a (Module.finrank ℚ (Fx W')) #St' → Φ)
      (e : Φ → MarkedProTwoPresentation.MarkedGeneratorIndex a (Module.finrank ℚ (Fx W')) #St' → MarkedProTwoPresentation.Z2)
      (q : Φ → MarkedProTwoPresentation.MarkedGeneratorIndex a (Module.finrank ℚ (Fx W')) #St' → MarkedProTwoPresentation.MarkedGeneratorIndex a (Module.finrank ℚ (Fx W')) #St' → MarkedProTwoPresentation.Z2)
      (r : Fin y → Φ) (I : Finset (Fin (Module.finrank ℚ (Fx W')))) (π : Φ →* W' ⧸ UnramifiedOffSetKernel W' St')
      (g : MarkedProTwoPresentation.MarkedGeneratorIndex a (Module.finrank ℚ (Fx W')) #St' → W'), LocalDataAtPlaces W' St' ν x e q r I π g

def Mx : Prop := ∀ (W : Subgroup (HE.GK ℚ)) [NumberField (Fx W)] (N : ℕ), TwoAdicTraceWeights.IsOpenContainingConjugations W → N ≠ 0 → 4 ∣ N →
  (∃ U : Ideal (𝓞 (Fx W)) → MvPolynomial (Ideal (𝓞 (Fx W))) ℤ,
    (∀ 𝔫, ∀ 𝔭 ∈ (U 𝔫).vars, 𝔭.IsMaximal ∧ (N : 𝓞 (Fx W)) ∉ 𝔭) ∧
    (∀ x, IsMultiplicativeSystem W N x → ∀ 𝔫, x 𝔫 = MvPolynomial.aeval x (U 𝔫) ∧
      ‖((x 𝔫 : Qb) : ℂ)‖ ≤ (Ideal.absNorm 𝔫 : ℝ) ^ 2) ∧
    ∀ t : Ideal (𝓞 (Fx W)) → Qb, (∀ 𝔭 : Ideal (𝓞 (Fx W)), 𝔭.IsMaximal → (N : 𝓞 (Fx W)) ∉ 𝔭 →
      ‖((t 𝔭 : Qb) : ℂ)‖ ≤ (Ideal.absNorm 𝔭 : ℝ) + 1) →
      IsMultiplicativeSystem W N (fun 𝔫 => MvPolynomial.aeval t (U 𝔫)) ∧
      ∀ 𝔭 : Ideal (𝓞 (Fx W)), 𝔭.IsMaximal → (N : 𝓞 (Fx W)) ∉ 𝔭 → U 𝔭 = MvPolynomial.X 𝔭) ∧
  ∀ (x : Ideal (𝓞 (Fx W)) → Qb) (a : 𝓞 (Fx W) → ℤ), IsMultiplicativeSystem W N x → (∀ 𝔫, ∃ z : ℤ, x 𝔫 = z) →
    (fun ν => ((a ν : ℤ) : ℂ)) = sr W x 0 ⊤ N → HilbertQuasimodularForms.HasHeckeRecurrence N a

end RealQuadraticModularity
end G
end PadicSections
