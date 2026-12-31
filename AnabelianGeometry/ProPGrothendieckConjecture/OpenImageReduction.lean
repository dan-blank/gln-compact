import AnabelianGeometry.ProPGrothendieckConjecture.OpenSubgroupStatement
import AnabelianGeometry.ProPGrothendieckConjecture.HigherDimensionalSources
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.Statements
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.LargestQuotientMain

noncomputable section
namespace ProPGrothendieck.OpenImageReduction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.FreeGroupTowers
open ProPGrothendieck.HigherDimensionalSources (HasVarietySource)
section
variable (p : ℕ) [Fact p.Prime] (P : Set ℕ) (Q : Type) [Group Q] [TopologicalSpace Q]
def IsProSigmaWithOddPrime : Prop := p ≠ 2 ∧ p ∈ P ∧ ∀ (U : OpenNormalSubgroup Q) q, q.Prime → q ∣ U.toSubgroup.index → q ∈ P
def IsSurfaceOrFreeProSigma : Prop := (∃ (g : ℕ) (a b : Fin g → Q), SfS P a b) ∨ ∃ (r : ℕ) (a : Fin r → Q), FeS P a
def IsTopologicallyFinitelyGenerated₃ {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (N : Subgroup E) : Prop :=
  ∃ s : Finset E, N = (Subgroup.closure (s : Set E)).topologicalClosure
variable {Q} {K k E : Type} [Field K] [Field k] [Algebra K k] [Group E] [TopologicalSpace E] (j : Q →* E) (π : E →* (k ≃ₐ[K] k))
def IsProSigmaExtension : Prop := IsProSigmaWithOddPrime p P Q ∧ Continuous j ∧ Function.Injective j ∧ π.ker = j.range
end
def ForallProfiniteGroups₂ (T : ∀ (p : ℕ) [Fact p.Prime] (_ : Set ℕ) (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q], Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ)
  (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q], IsProSigmaWithOddPrime p P Q → T p P Q
def ForallProSigmaExtensions (T : ExtensionCondition₂) : Prop := ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (K k Q E : Type) [Field K] [CharZero K] [Field k] [Algebra K k]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (j : Q →* E) (π : E →* (k ≃ₐ[K] k)),
  IsProSigmaExtension p P j π → T p P K k Q E j π
def SchreierForClosedSurfaces : Prop := ForallProSigmaExtensions fun p _ P _ _ Q E _ _ _ _ _ _ _ j _ => ∀ (g : ℕ) (a b : Fin g → Q) (R : Subgroup E), SfS P a b → IsOpen (R : Set E) →
  ∃ (n : ℕ) (a' b' : Fin n → R.comap j), SfS P a' b' ∧ ∀ (s : R) u, ConjActsOnSecondHomologyBy p a b j s.1 u ↔ ConjActsOnSecondHomologyBy p a' b' (j.subgroupComap R) s u
def ProSigmaFreeSchreier : Prop := ForallProfiniteGroups₂ fun p _ P Q _ _ _ => ∀ V : Subgroup Q, IsOpen (V : Set Q) → IsProSigmaWithOddPrime p P V ∧
  ∀ (r : ℕ) (a : Fin r → Q), FeS P a → ∃ a' : Fin (rk V r) → V, FeS P a'
def SurfaceOrFreeGroupProperties : Prop := ForallProfiniteGroups₂ fun p _ P Q _ _ _ => IsSurfaceOrFreeProSigma P Q → IsTopologicallyFinitelyGenerated₃ (⊤ : Subgroup Q) ∧ (∀ d : Q, IsOfFinOrder d → d = 1) ∧
  (∀ (V : OpenSubgroup Q) d, (∀ v ∈ V, d * v = v * d) → d = 1) ∧ ∃ x y : Q, x * y * x⁻¹ * y⁻¹ ∉ primeSetResidualKernel {p} {1}
end ProPGrothendieck.OpenImageReduction
