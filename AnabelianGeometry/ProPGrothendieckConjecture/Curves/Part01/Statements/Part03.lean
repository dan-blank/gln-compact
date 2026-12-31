import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Conclusion
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Levels

noncomputable section
namespace ProPGrothendieck.CurveTowers.A
open Filter IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.IR (ContinuousTwistedCocycles ActsIrreduciblyOnLayer DetectsOrderPTranslations cs)
section
variable (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q]
abbrev HomSpace (Q : Type) [Group Q] [TopologicalSpace Q] := Q →ₜ* Multiplicative ℤ_[p]
def AgreeOnCocyclesAtCommutators {P : Type} [Group P] (k k' : P → Q) : Prop := ∀ ψ : Q →* ℂ_[p], Continuous ψ → ∀ c ∈ ContinuousTwistedCocycles ψ, ∀ y ∈ commutator P, c (k y) = c (k' y)
def PowerCommutatorSubgroup {N : Type} [Group N] (m : ℕ) (T : Set N) : Subgroup N := ⁅Subgroup.closure ((· ^ m) '' T), Subgroup.closure ((· ^ m) '' T)⁆
end
def L0 : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] (κ : E →* MulAut Y.Q) (U : OpenSubgroup E) e (τ : U →* Matrix (Fin e) (Fin e) ℤ_[p]) (N : Subgroup E) (s : Y.Q ≃ₜ* Y.Q) m,
  (Continuous fun z : E × Y.Q => κ z.1 z.2) → MulAut.conj.range ≤ κ.range → (∀ n (l : HomSpace p Y.Q) y, l (κ n y) = l y) → ActsIrreduciblyOnLayer p (cs κ.range) ⊤ → DetectsOrderPTranslations p (cs κ.range) ⊤ → Continuous τ → N.Normal → (∀ u, τ u = 1 → u.1 ∈ N) → m ≠ 0 →
  (∀ (l : HomSpace p Y.Q) y, (p : ℤ_[p]) ^ 2 ∣ (l (s y)).toAdd - (l y).toAdd) → (∀ n ∈ PowerCommutatorSubgroup m N, AgreeOnCocyclesAtCommutators p (s ∘ κ n) (κ n ∘ s)) → ∀ (l : HomSpace p Y.Q) y, l (s y) = l y
end ProPGrothendieck.CurveTowers.A
