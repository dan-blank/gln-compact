import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FoxMatrixStatements

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped MvPowerSeries.WithPiTopology
section
variable {V R : Type} [Group V] [TopologicalSpace V] [CommRing R] [TopologicalSpace R] (χ ψ : V →* R)
def IsTracePowerOverDet (k : V → V) (γ : R) : Prop := ∃ A, IsActionOnCohomology ψ k A ∧ γ * LinearMap.det A = LinearMap.trace _ _ A ^ Module.finrank R (TwistedFirstCohomology ψ)
end
section
variable (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] (G : Set (Q → Q)) (O : Subgroup Q)
def CommutatorTracesDetectTranslation (ζ : O →* ℂ_[p]) : Prop := ∃ (ψ : O →* ℂ_[p]) (N : Subgroup (Equiv.Perm O)) (A : _) (B : _), Continuous ψ ∧ ψ ≠ 1 ∧ ψ * ζ ≠ 1 ∧ (∀ k ∈ N, ⇑k ∈ HomologyTrivialStabilizer₂ p G O) ∧ ∃ k ∈ ⁅N, N⁆, IsActionOnCohomology ψ k A ∧ IsActionOnCohomology (ψ * ζ) k B ∧
  LinearMap.trace _ _ A ≠ LinearMap.trace _ _ B
def DetectsOrderPTranslations : Prop := ∀ ζ : O →* ℂ_[p], Continuous ζ → ζ ≠ 1 → ζ ^ p = 1 → CommutatorTracesDetectTranslation p G O ζ
def R2 : Prop := ∃ (ψ : Fin 2 → O →* DualNumber ℂ_[p]) (k : Fin 2 → O → O) (γ : Matrix (Fin 2) (Fin 2) (DualNumber ℂ_[p])), (∀ i, Continuous (ψ i) ∧ k i ∈ HomologyTrivialStabilizer₂ p G O ∧ ∀ j, IsTracePowerOverDet (ψ i) (k j) (γ i j)) ∧
  (∀ y, (ψ 0 y).fst = (ψ 1 y).fst) ∧ (∃ y, (ψ 0 y).fst ≠ 1) ∧ (γ.map (·.snd)).det ≠ 0
def LiesInFrattiniSubgroup : Prop := ∀ f : Q →* Multiplicative (ZMod p), Continuous f → O ≤ f.ker
end
def NormalSubgroupsSpanEqually : Prop := ∀ (p : ℕ) [Fact p.Prime] (I K N : Type) [Finite I] [Field K] [Algebra (MvPowerSeries I ℚ_[p]) K] [IsFractionRing (MvPowerSeries I ℚ_[p]) K] [Group N] r (ρ : N →* Matrix (Fin r) (Fin r) K)
  (d : K) (a : N → ℕ → Matrix (Fin r) (Fin r) (MvPowerSeries I ℚ_[p])) (M : Subgroup N), p ≠ 2 → d ≠ 0 → (∀ u k, d • (ρ u - 1) ^ k = (a u k).map (algebraMap _ K) ∧ ∀ i j, k ≤ (a u k i j).order) →
  Submodule.span K (Set.range ρ) = ⊤ → M = commutator N ∨ (∃ (_ : TopologicalSpace N) (_ : IsTopologicalGroup N) (_ : CompactSpace N) (e : ℕ) (τ : N →* Matrix (Fin e) (Fin e) ℤ_[p]), Continuous τ ∧ M = τ.ker ∧
    ∀ k, Continuous (a · k)) → Submodule.span K (ρ '' M) = ⊤
def B1 : Prop := ∀ (K N I : Type) [Field K] [Monoid N] [Fintype I] r (ρ : I → N →* Matrix (Fin r) (Fin r) K) (D : I → N → Matrix (Fin r) (Fin r) K), Submodule.span K (Set.range fun u i => ρ i u) = ⊤ →
  (∀ i u v, D i (u * v) = D i u * ρ i v + ρ i u * D i v) → (∀ u, ∑ i, (D i u).trace = 0) → ∀ i, ∃ Z, ∀ u, D i u = Z * ρ i u - ρ i u * Z
def CompleteDVRSeriesStatement : Prop := ∀ (A I : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [Finite I], UniqueFactorizationMonoid (MvPowerSeries I A)
def ForallCompactLayerPair (T : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] (_ _ : Subgroup (MulAut Q)) (O _ : Subgroup Q) (h : ℕ), (Fin h ⊕ Fin h → O) → (O →* SurfacePowerSeriesRing p h) → Prop) : Prop :=
  ForallSurfaceGroupAutomorphisms fun p _ Q _ _ _ G => ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] (κ : E →* MulAut Q) M O O' h x χ, (Continuous fun z : E × Q => κ z.1 z.2) → G = κ.range → IsOpenCharacteristicSubgroup O → IsOpenCharacteristicSubgroup O' → O' ≤ O → IsUniversalSurfaceCharacter x χ →
    (∀ k, k ∈ M ↔ k ∈ G ∧ ∀ l : Q → ℂ_[p], IsZeroExtendedHom O' l → l ∘ k = l) → ActsIrreduciblyOnLayer p ((↑) '' (G : Set (MulAut Q))) O → T p Q G M O O' h x χ
abbrev cs {Q : Type} [Group Q] (G : Subgroup (MulAut Q)) : Set (Q → Q) := (↑) '' (G : Set (MulAut Q))
def R1 : Prop := ForallCompactLayerPair fun p _ _ _ _ G M O _ _ x χ => SurfaceGramDetNeZero (cs M) x χ ∧ SurfaceGramDetNeZero (cs ⁅M, M⁆) x χ ∧ (R2 p (cs G) O → R2 p (cs M) O)
def F2 : Prop := ForallSurfaceLayer fun p _ _ _ _ _ O h x χ => ∀ y, ∃ (α : _ → SurfacePowerSeriesRing p h) (β : Matrix _ _ (MvPowerSeries ((Fin h ⊕ Fin h) × Bool) ℤ_[p])), ∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
  (e : _ →+* R) (e₁ e₂ e₃ : SurfacePowerSeriesRing p h →+* R) (v c b : O → R), Continuous e → Continuous e₁ → Continuous e₂ → Continuous e₃ → (∀ i, e (X (i, true)) = e₁ (X i) ∧ e (X (i, false)) = e₂ (X i) ∧ e₃ (1 + X i) = e₁ (1 + X i) * e₂ (1 + X i)) →
  c ∈ ContinuousTwistedCocycles (e₁.toMonoidHom.comp χ) → v ∈ ContinuousTwistedCocycles (e₂.toMonoidHom.comp χ) → Continuous b → (∀ s t, b (s * t) = b s + e₃ (χ s) * b t + v s * e₁ (χ s) * c t) → b y = ∑ i, e₃ (α i) * b (x i) + ∑ i, ∑ j, e (β i j) * v (x i) * c (x j)
def F3 : Prop := ForallSurfaceLayer fun p _ _ _ _ _ O h x χ => ∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (e : MvPowerSeries ((Fin h ⊕ Fin h) × Bool) ℤ_[p] →+* R) (e₁ e₂ : SurfacePowerSeriesRing p h →+* R) (v c : O → R) (w : _ → R),
  Continuous e → Continuous e₁ → Continuous e₂ → (∀ i, e (X (i, true)) = e₁ (X i) ∧ e (X (i, false)) = e₂ (X i)) → c ∈ ContinuousTwistedCocycles (e₁.toMonoidHom.comp χ) → v ∈ ContinuousTwistedCocycles (e₂.toMonoidHom.comp χ) →
  ((∃ b : O → R, Continuous b ∧ (∀ s t, b (s * t) = b s + e₂ (χ s) * e₁ (χ s) * b t + v s * e₁ (χ s) * c t) ∧ b ∘ x = w) ↔
    ∀ M : _ → GL (Fin 3) R, (∀ i, (M i).1 = !![e₂ (1 + X i) * e₁ (1 + X i), v (x i) * e₁ (1 + X i), w i; 0, e₁ (1 + X i), c (x i); 0, 0, 1]) → rel (M ∘ .inl) (M ∘ .inr) = 1)
def SurfaceRankInPowerSeriesRing : Prop := ForallSurfaceLayer fun p _ _ _ _ G O h x χ => ∀ G' ⊆ G, R2 p G' O ↔ ∃ (k : Fin 2 → O → O) (γ : Fin 2 → SurfacePowerSeriesRing p h) (i : Fin 2 → _), (∀ j, k j ∈ HomologyTrivialStabilizer₂ p G' O ∧ ∃ J t δ, IsSurfaceCohomologyMatrix x χ (k j) J t δ ∧ γ j * δ = t ^ (2 * h - 2)) ∧
  (of fun a b => pderiv (R := ℤ_[p]) (i a) (γ b)).det ≠ 0
def AbelianQuotientLayerCocycles : Prop := ∀ (V R : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] (U : Subgroup V) [U.Normal] (I : Type) [Fintype I] (χ : V →* R) (ψ : I → V →* R) (m : Rˣ),
  IsOpen (U : Set V) → Continuous χ → (m : R) = U.index → U.index ≠ 0 → (∀ i, U ≤ (ψ i).ker) → (∀ y, (y ∈ U → ∑ i, ψ i y = m) ∧ (y ∉ U → ∑ i, ψ i y = 0)) → ∀ c ∈ ContinuousTwistedCocycles (χ.comp U.subtype),
    ∃ b : I → V → R, (∀ i, b i ∈ ContinuousTwistedCocycles (χ * ψ i)) ∧ ∃ a, ∀ y : U, c y = ∑ i, b i y + a * (χ y - 1)
def T2 : Prop := ForallCompactLayerPair fun p _ _ _ _ G _ O _ _ _ _ => LiesInFrattiniSubgroup p O → DetectsOrderPTranslations p (cs G) O
end ProPGrothendieck.IR
