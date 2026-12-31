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
def CocycleSpan : Submodule K (O → K) := .span K {w | ∃ z, IsContinuousCocycle₃ θ z ∧ w = a ∘ z}
def CoboundarySpan : Submodule K (O → K) := .span K {fun x => a (θ x) - 1}
variable (χ : O →* R) (m : O → R)
end
section
variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] {W : FrobeniusGroupData₂ p E} (L : ProfiniteLayer W)
def ProfiniteLayer.k (N : Subgroup E) : N → L.O → L.O := fun u => L.κ u
def ProfiniteLayer.P1 (ψ : L.O →* (PadicAlgCl p)) : Prop := ∀ x q z α, (x, q) ∈ W.Ph → ψ ∘ L.κ x = ψ → IsContinuousCocycle₃ ψ z → z ∉ CoboundarySpan ψ (RingHom.id _) → z ∘ L.κ x - α • z ∈ CoboundarySpan ψ (RingHom.id _) → ‖W.ι α‖ ^ 2 = q
def ProfiniteLayer.IsLayerInclusion (L' : ProfiniteLayer W) (i : L'.O →ₜ* L.O) : Prop := ∀ x, L.j (i x) = L'.j x
structure UniversalCharacter₂ (o : Subring (PadicAlgCl p)) where
  θ : L.O →* MvPowerSeries (Fin L.d) o
  γ : E →* (MvPowerSeries (Fin L.d) o ≃ₐ[o] MvPowerSeries (Fin L.d) o)
  oi : IsIntegersOfFiniteExtension o
  ct : Continuous θ ∧ Continuous fun z : E × MvPowerSeries (Fin L.d) o => γ z.1 z.2
  val : ∀ x, (L.l x = 1 → θ x = 1) ∧ ∀ i, L.l x = ofAdd (Pi.single i 1) → θ x = 1 + X i
  eqv : ∀ e x, γ e (θ x) = θ (L.κ e x)
variable {L} {o : Subring (PadicAlgCl p)}
abbrev ge (σ : Type) (o : Subring (PadicAlgCl p)) := algebraMap (MvPowerSeries σ o) (FractionRing (MvPowerSeries σ o))
end
def ForAllWeightData (T : ∀ (p : ℕ) [Fact p.Prime] (E : Type) [Group E] [TopologicalSpace E] [Pf E], FrobeniusGroupData₂ p E → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : Type) [Group E] [TopologicalSpace E] [Pf E] (W : FrobeniusGroupData₂ p E), p ≠ 2 → W.Ax → T p E W
def ForAllProfiniteLayers (T : ∀ (p : ℕ) [Fact p.Prime] (E : Type) [Group E] [TopologicalSpace E] [Pf E] (W : FrobeniusGroupData₂ p E), ProfiniteLayer W → Prop) : Prop := ForAllWeightData fun p _ E _ _ _ W => ∀ L, T p E W L
def ForAllIntegerRings (T : ∀ (p : ℕ) [Fact p.Prime], Subring (PadicAlgCl p) → ℕ → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] o d, IsIntegersOfFiniteExtension o → T p o d
section
variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] {W : FrobeniusGroupData₂ p E} (L : ProfiniteLayer W)
def ProfiniteLayer.z : Fin (L.h + 2) ⊕ Fin (L.h + 2) → L.O := Sum.elim L.S.a L.S.b
def mu {A : Type} [CommRing A] {g : ℕ} (x y : Fin g ⊕ Fin g → A) : A := ∑ i, (x (.inl i) * y (.inr i) - x (.inr i) * y (.inl i))
def ProfiniteLayer.IsKernelModPrimePow (L' : ProfiniteLayer W) (i : L'.O →ₜ* L.O) (n : ℕ) : Prop := L.IsLayerInclusion L' i ∧ ∀ x, x ∈ Set.range i ↔ ∀ k, (p : ℤ_[p]) ^ n ∣ (L.l x).toAdd k
def pb {B : Type} [Group B] [TopologicalSpace B] (W : FrobeniusGroupData₂ p B) (π : E →ₜ* B) : FrobeniusGroupData₂ p E :=
  ⟨W.G.comap π.toMonoidHom, π.toMonoidHom.ker, {z | (π z.1, z.2) ∈ W.Ph}, W.ι, W.χ.comp π.toMonoidHom⟩
end
def W2 : Prop := ForAllWeightData fun p _ E _ _ _ W => ∀ (U : Subgroup E) (V : Type) [AddCommGroup V] [Module (PadicAlgCl p) V] (ρ : U →* Module.End (PadicAlgCl p) V), W.IsSheafRepresentation ρ →
  (W.WeightsSatisfy ρ (1 ≤ ·) ∨ ∃ (A : Submodule (PadicAlgCl p) V) (w : ℝ), A ≠ ⊥ ∧ w < 1 ∧ (∀ x, ∀ v ∈ A, ρ x v ∈ A) ∧ ∀ (x : U) q α, ∀ v ∈ A, (x.1, q) ∈ W.Ph → v ≠ 0 → ρ x⁻¹ v = α • v → ‖W.ι α‖ ^ 2 = q ^ w) ∧
  ((∀ (x : U) q, (x.1, q) ∈ W.Ph → ‖W.ι (ρ x⁻¹).det‖ ^ 2 = q ^ Module.finrank (PadicAlgCl p) V) → HasNoProperStableSubspace ρ ∨ W.WeightsSatisfy ρ (1 ≤ ·) → W.WeightsSatisfy ρ (· = 1))
def R0 : Prop := (∀ (p : ℕ) [Fact p.Prime], ∃ o, IsIntegersOfFiniteExtension (p := p) o) ∧ ForAllIntegerRings fun p _ o _ => IsDiscreteValuationRing o ∧ CompactSpace o ∧ (∀ x : o, IsUnit x ↔ ‖x.1‖ = 1) ∧
  (∀ t : ℤ_[p], algebraMap ℚ_[p] _ t ∈ o) ∧ ∀ S : Finset (PadicAlgCl p), ∃ o' ≥ o, IsIntegersOfFiniteExtension o' ∧ ∃ n, ∀ x ∈ S, (p : (PadicAlgCl p)) ^ n * x ∈ o' ∧ (‖x‖ ≤ 1 → x ∈ o')
def TorsionPointsDense : Prop := ForAllIntegerRings fun p _ o d => ∀ f : MvPowerSeries (Fin d) o, f ≠ 0 → ∃ n ≥ 1, (∃ a, IsTorsionPointEvaluation a ∧ a f ≠ 0) ∧ ∀ ζ : Fin d → (PadicAlgCl p), ζ ^ p ^ n = 1 →
  ζ ∈ Submonoid.closure {ξ : Fin d → (PadicAlgCl p) | ξ ^ p ^ n = 1 ∧ ∃ a, IsTorsionPointEvaluation a ∧ a f ≠ 0 ∧ ∀ i, a (1 + X i) = ξ i}
def CocyclesFromValues : Prop := ForAllProfiniteLayers fun p _ _ _ _ _ _ L => ∀ (o : Subring (PadicAlgCl p)) (σ : Type) [Finite σ] (θ χ : L.O →* MvPowerSeries σ o), IsIntegersOfFiniteExtension o → Continuous θ → Continuous χ →
  (∀ v, mu (θ ∘ L.z - 1) v = 0 ↔ ∃ z, IsContinuousCocycle₃ θ z ∧ z ∘ L.z = v) ∧ (∃ J : L.O → _ → MvPowerSeries σ o, (∀ z, IsContinuousCocycle₃ θ z → ∀ x, z x = ∑ i, J x i * z (L.z i)) ∧
    ∀ z, IsContinuousCocycle₃ (constantCoeff.toMonoidHom.comp θ) z → ∀ x, z x = ∑ i, constantCoeff (J x i) * z (L.z i)) ∧
  ∀ m, IsContinuousCocycle₃ χ m → ∃ u : _ → MvPowerSeries σ o, ∀ b, IsContinuousCocycle₃ θ b → ∀ v, mu ((χ * θ) ∘ L.z - 1) v = ∑ i, u i * b (L.z i) ↔
    ∃ c, Continuous c ∧ (∀ x y, c (x * y) = c x + χ x * θ x * c y + m x * θ x * b y) ∧ c ∘ L.z = v
def BU : Prop := ∀ (K M D : Type) [Field K] [Monoid M] [Finite D] (V : D → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Module.Finite K (V i)]
  (ρ : ∀ i, M →* Module.End K (V i)), (∀ i, Submodule.span K (Set.range (ρ i)) = ⊤ ↔ HasNoProperStableSubspace (ρ i) ∧ ∀ s, (∀ u, Commute s (ρ i u)) → ∃ c : K, s = c • 1) ∧
  ((∀ i, Submodule.span K (Set.range (ρ i)) = ⊤) → (∀ i k, i ≠ k → ∀ s : V i →ₗ[K] V k, (∀ u, s ∘ₗ ρ i u = ρ k u ∘ₗ s) → s = 0) → Submodule.span K (Set.range fun u i => ρ i u) = ⊤)
def LowOrderTerms : Prop := ∀ (K I : Type) [Field K] (V : Submodule K (I → K)) (w₀ : I → I → K) (w : V →ₗ[K] I → I → K), Finite I → 4 ≤ Module.finrank K V → CharZero K →
  ((∀ i k, w₀ i k = -w₀ k i) → (∀ y : V, ∀ i k l, w₀ i k * y.1 l + w₀ k l * y.1 i + w₀ l i * y.1 k = 0) → w₀ = 0) ∧
  ((∀ y i k, w y i k = -w y k i) → (∀ y i k l, w y i k * y.1 l + w y k l * y.1 i + w y l i * y.1 k = 0) → ∃ c : I → K, ∀ y i k, w y i k = c i * y.1 k - c k * y.1 i)
def ForAllFirstLayerSettings (T : ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (X : HyperbolicMarkedExtension p g 0) (_ : FrobeniusGroupData₂ p X.E), Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (X : HyperbolicMarkedExtension p g 0) (W : FrobeniusGroupData₂ p X.E), p ≠ 2 → W.Ax →
  W.Z = X.M.π.toMonoidHom.ker → W.χ = X.χ.comp X.M.π.toMonoidHom → X.IsZariskiDenseInSymplectic W.G → T p g X W
def L0 : Prop := ForAllFirstLayerSettings fun p _ _ _ W => ∃ L : ProfiniteLayer W, Set.range L.j = W.Z ∧ L.P1 1 ∧ ∀ x, L.l x = 1 → ∀ l : L.O →ₜ* Multiplicative ℤ_[p], l x = 1
end ProPGrothendieck.MarkedExtensions₂.B
