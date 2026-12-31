import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.ClopenClassStatements
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FrobeniusGroupData

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Filter MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
section
variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] (W : FrobeniusGroupData₂ p E)
def IsInUnipotentPart {O : Type} [Group O] [TopologicalSpace O] (κ : E →* MulAut O) (x : O) : Prop := ∃ (U : OpenSubgroup E) (k : ℕ), ∀ u : List E, u.length = k → (∀ y ∈ u, y ∈ U ∧ y ∈ W.G) →
  ∀ l : O →ₜ* Multiplicative ℤ_[p], l (u.foldr (fun y z => κ y z * z⁻¹) x) = 1
structure ProfiniteLayer where
  O : Type
  [o1 : Group O] [o2 : TopologicalSpace O] [o3 : Pf O]
  (h d : ℕ)
  S : CuspidalExtension.ProPSurfaceGroup p (h + 2) 0 O
  j : O →ₜ* E
  κ : E →* MulAut O
  l : O →ₜ* Multiplicative (Fin d → ℤ_[p])
  inj : Function.Injective j
  act : ∀ e x, j (κ e x) = e * j x * e⁻¹
  ex : ∀ e, S.HasCuspExponent (κ e) (W.χ e)
  fib : (∀ x, j x ∈ W.Z) ∧ ∀ᶠ z in nhds 1, z ∈ W.Z → z ∈ Set.range j
  onto : Function.Surjective l
  ker : ∀ x, l x = 1 ↔ IsInUnipotentPart W κ x
  four : 4 ≤ d
attribute [instance] ProfiniteLayer.o1 ProfiniteLayer.o2 ProfiniteLayer.o3
def IsIntegersOfFiniteExtension (o : Subring (PadicAlgCl p)) : Prop := ∃ L : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] L ∧ ∀ x, x ∈ o ↔ x ∈ L ∧ ‖x‖ ≤ 1
def IsTorsionPointEvaluation {o : Subring (PadicAlgCl p)} {σ : Type} (a : MvPowerSeries σ o →+* (PadicAlgCl p)) : Prop := Continuous a ∧ (∀ x, a (C x) = x) ∧ ∃ n, ∀ i, a (1 + X i) ^ p ^ n = 1
end
section
variable {O R K M : Type} [Group O] [TopologicalSpace O] [CommRing R] [TopologicalSpace R] [CommRing K] (θ : O →* R) (a : R →+* K)
def IsContinuousCocycle₃ (z : O → R) : Prop := Continuous z ∧ ∀ x y, z (x * y) = z x + θ x * z y
def CoboundarySpan : Submodule K (O → K) := .span K {fun x => a (θ x) - 1}
variable (χ : O →* R) (m : O → R)
end
section
variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] {W : FrobeniusGroupData₂ p E} (L : ProfiniteLayer W)
def ProfiniteLayer.k (N : Subgroup E) : N → L.O → L.O := fun u => L.κ u
def ProfiniteLayer.P1 (ψ : L.O →* (PadicAlgCl p)) : Prop := ∀ x q z α, (x, q) ∈ W.Ph → ψ ∘ L.κ x = ψ → IsContinuousCocycle₃ ψ z → z ∉ CoboundarySpan ψ (RingHom.id _) → z ∘ L.κ x - α • z ∈ CoboundarySpan ψ (RingHom.id _) → ‖W.ι α‖ ^ 2 = q
structure UniversalCharacter₂ (o : Subring (PadicAlgCl p)) where
  θ : L.O →* MvPowerSeries (Fin L.d) o
  γ : E →* (MvPowerSeries (Fin L.d) o ≃ₐ[o] MvPowerSeries (Fin L.d) o)
  oi : IsIntegersOfFiniteExtension o
  ct : Continuous θ ∧ Continuous fun z : E × MvPowerSeries (Fin L.d) o => γ z.1 z.2
  val : ∀ x, (L.l x = 1 → θ x = 1) ∧ ∀ i, L.l x = ofAdd (Pi.single i 1) → θ x = 1 + X i
  eqv : ∀ e x, γ e (θ x) = θ (L.κ e x)
variable {L} {o : Subring (PadicAlgCl p)}
end
section
variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] {W : FrobeniusGroupData₂ p E} (L : ProfiniteLayer W)
def ProfiniteLayer.z : Fin (L.h + 2) ⊕ Fin (L.h + 2) → L.O := Sum.elim L.S.a L.S.b
def mu {A : Type} [CommRing A] {g : ℕ} (x y : Fin g ⊕ Fin g → A) : A := ∑ i, (x (.inl i) * y (.inr i) - x (.inr i) * y (.inl i))
end
def BU : Prop := ∀ (K M D : Type) [Field K] [Monoid M] [Finite D] (V : D → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Module.Finite K (V i)]
  (ρ : ∀ i, M →* Module.End K (V i)), (∀ i, Submodule.span K (Set.range (ρ i)) = ⊤ ↔ HasNoProperStableSubspace (ρ i) ∧ ∀ s, (∀ u, Commute s (ρ i u)) → ∃ c : K, s = c • 1) ∧
  ((∀ i, Submodule.span K (Set.range (ρ i)) = ⊤) → (∀ i k, i ≠ k → ∀ s : V i →ₗ[K] V k, (∀ u, s ∘ₗ ρ i u = ρ k u ∘ₗ s) → s = 0) → Submodule.span K (Set.range fun u i => ρ i u) = ⊤)
def ForAllFirstLayerSettings (T : ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (X : HyperbolicMarkedExtension p g 0) (_ : FrobeniusGroupData₂ p X.E), Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (X : HyperbolicMarkedExtension p g 0) (W : FrobeniusGroupData₂ p X.E), p ≠ 2 → W.Ax →
  W.Z = X.M.π.toMonoidHom.ker → W.χ = X.χ.comp X.M.π.toMonoidHom → X.IsZariskiDenseInSymplectic W.G → T p g X W
def L0 : Prop := ForAllFirstLayerSettings fun p _ _ _ W => ∃ L : ProfiniteLayer W, Set.range L.j = W.Z ∧ L.P1 1 ∧ ∀ x, L.l x = 1 → ∀ l : L.O →ₜ* Multiplicative ℤ_[p], l x = 1
end ProPGrothendieck.MarkedExtensions₂.B
