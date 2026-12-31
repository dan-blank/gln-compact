import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeQuotientStatements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FrattiniTrivialStatements

noncomputable section
namespace ProPGrothendieck.SO.V
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SO.U (IsFreeProPQuotient IsUniversalNormHom)
section
variable (p : ℕ) [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] (K : Subgroup V)
variable {M : Type} [AddCommGroup M] (ρ : Representation ℤ V M)
def IsSmoothPrimaryTorsion : Prop := ∀ m, IsOpen {g | ρ g m = m} ∧ ∃ n, p ^ n • m = 0
def Z1 (d : V → M) : Prop := IsLocallyConstant (fun g : K => d g) ∧ ∀ g ∈ K, ∀ h ∈ K, d (g * h) = d g + ρ g (d h)
def Z2 (c : V → V → M) : Prop := IsLocallyConstant c.uncurry ∧ ∀ g h k, ρ g (c h k) + c g (h * k) = c (g * h) k + c g h
def IsCoboundaryOn (c : V → V → M) (u : V → M) : Prop := IsLocallyConstant (fun g : K => u g) ∧ ∀ g ∈ K, ∀ h ∈ K, c g h = u g + ρ g (u h) - u (g * h)
def DetectsDegreeTwoClasses : Prop := IsOpen (K : Set V) ∧ ∀ (M : Type) [AddCommGroup M] [Finite M] (ρ : Representation ℤ V M) c u, IsSmoothPrimaryTorsion p ρ → (∀ m : M, p • m = 0) → Z2 ρ c → IsCoboundaryOn K ρ c u → ∃ u, IsCoboundaryOn ⊤ ρ c u
variable (V) in
def DetectingSubgroupsIntersection : Subgroup V := sInf {U | U.Normal ∧ DetectsDegreeTwoClasses p U}
end
abbrev AV := U.AV
open MulAction Subgroup
section
variable (p : ℕ) [Fact p.Prime] {B : Type} [Group B] [TopologicalSpace B] {M : Type} [AddCommGroup M] (ρ : Representation ℤ B M) {S : Type} [MulAction B S] (W U : Subgroup B)
def d0 (w : S → M) (g : B) (s : S) : M := ρ g (w (g⁻¹ • s)) - w s
def IsRightInvariant₂ {A : Type} (u : B → A) : Prop := ∀ g, ∀ w ∈ W, u (g * w) = u g
def HomomorphismSpan : Submodule ℂ_[p] (B → ℂ_[p]) := .span _ {l | IsZeroExtendedHom U l}
def tk (g : B) : ℂ_[p] := LinearMap.trace _ _ (Classical.epsilon fun A : Module.End ℂ_[p] (HomomorphismSpan p U) => ∀ l, (A l).1 = fun y => l.1 (g⁻¹ * y * g))
def ClassDyingOnMaximalSubgroups : Prop := ∃ c : B → B → ZMod p, Z2 1 c ∧ IsRightInvariant₂ W c ∧ (∀ g, IsRightInvariant₂ W (c g)) ∧ (∀ u, ¬ IsCoboundaryOn ⊤ 1 c u) ∧ ∀ U : Subgroup B, IsOpen (U : Set B) → U.index = p → W ≤ U ∧ ∃ u, IsRightInvariant₂ W u ∧ IsCoboundaryOn U 1 c u
def IsProcyclic : Prop := ∃ z : B, (U : Set B) = _root_.closure (zpowers z : Set B)
end
def FreeOfNoDegreeTwoClass : Prop := AV fun p _ G _ _ => ∀ K : Subgroup G, K.Normal → (∀ c : G → G → ZMod p, Z2 1 c → IsRightInvariant₂ K c → (∀ g, IsRightInvariant₂ K (c g)) → ∃ u, IsRightInvariant₂ K u ∧ IsCoboundaryOn ⊤ 1 c u) → IsFreeProPQuotient p K
def FZ : Prop := AV fun p _ G _ _ => IsFreeProPQuotient p (⊥ : Subgroup G) → ∃ (n : ℕ) (x : Fin n → G), Dense (Subgroup.closure (Set.range x) : Set G) ∧ Module.finrank ℂ_[p] (HomomorphismSpan p (⊤ : Subgroup G)) = n ∧ (∀ O : Subgroup G, IsOpen (O : Set G) → IsFreeProPQuotient p (⊥ : Subgroup O)) ∧
  (∀ a : Fin n → Multiplicative ℤ_[p], ∃ t : G →* Multiplicative ℤ_[p], Continuous t ∧ t ∘ x = a) ∧ ∀ (M : Type) [AddCommGroup M] (ρ : Representation ℤ G M), IsSmoothPrimaryTorsion p ρ → (∀ a, ∃ d, Z1 ⊤ ρ d ∧ d ∘ x = a) ∧ ∀ c, Z2 ρ c → ∃ u, IsCoboundaryOn ⊤ ρ c u
def FreeProPCentralizers : Prop := AV fun p _ G _ _ => IsFreeProPQuotient p (⊥ : Subgroup G) → ∀ z ≠ (1 : G), z ^ p ≠ 1 ∧ IsProcyclic (centralizer {z}) ∧ centralizer {z ^ p} = centralizer {z} ∧ ((centralizer {z}).Normal → Module.finrank ℂ_[p] (HomomorphismSpan p (⊤ : Subgroup G)) ≤ 1)
def K0 : Prop := AV fun p _ G _ _ => ∀ U ≥ DetectingSubgroupsIntersection p G, IsOpen (U : Set G) → DetectingSubgroupsIntersection p U = (DetectingSubgroupsIntersection p G).subgroupOf U
def TA : Prop := AV fun p _ B _ _ => ∀ (U : Subgroup B), ∀ O ≤ U, IsOpen (O : Set B) → U ≤ normalizer (O : Set B) → FiniteDimensional ℂ_[p] (HomomorphismSpan p O) ∧ tk p O 1 = Module.finrank ℂ_[p] (HomomorphismSpan p O) ∧ ∀ g ∈ normalizer (U : Set B) ⊓ normalizer (O : Set B),
  O.relIndex U * tk p U g = ∑ᶠ q : U ⧸ O.subgroupOf U, tk p O (g * q.out.1) ∧ (∀ o ∈ O, tk p O (g * o) = tk p O g) ∧ (∀ n, ¬ p ∣ n → tk p O (g ^ n) = tk p O g) ∧
    ∀ (B' : Type) [Group B'] [TopologicalSpace B'] [MeasureValuedCocycles.Pf B'] (π : B' →* B) g', Continuous π → O ≤ π.range → π g' = g → (∀ l : B' → ℂ_[p], IsZeroExtendedHom (O.comap π) l → ∀ y ∈ π.ker, l y = 0) → tk p (O.comap π) g' = tk p O g
def ExponentPQuotientStatement : Prop := ForallSurfaceGroups fun p _ Y => ∀ W : Subgroup Y.Q, (∀ (P : Type) [Group P] [Finite P] (t : Y.Q →* P), (∀ a : P, a ^ p = 1) → commutator P ≤ center P → IsLocallyConstant t → W ≤ t.ker) → ClassDyingOnMaximalSubgroups p W
end ProPGrothendieck.SO.V
