import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.OuterActionStatements
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.HyperbolicCurveStatements
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.RamifiedTowerDefs
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.ClopenClassStatements
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FrobeniusGroupData
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.DenseActionStatements

noncomputable section
namespace ProPGrothendieck.IR.SingleIrreducibleLayer
open IntermediateField ProPGrothendieck.MeasureValuedCocycles Cardinal
open ProPGrothendieck.MarkedExtensions₂ (FrobeniusGroupData₂ WK IsFrobeniusOffSet)
open ProPGrothendieck.MarkedExtensions₂.M (IsInertiaMap GaussPoints₂ PowerBasisAtGaussPoints DecompositionGroupResidueField)
open ProPGrothendieck.SurfaceActionWeightCriterion (LiesOverGaussPoint ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped MvPowerSeries.WithPiTopology
section
variable {Q E k Ω : Type} [Group Q] [TopologicalSpace Q] [Group E] [Field k] [Field Ω] [Algebra k Ω] {F : IntermediateField k Ω} (j : Q →* E) (π : E →* (Ω ≃ₐ[F] Ω))
def ConjugatesActionBy (s : Ω → Ω) (c : MulAut Q) : Prop := Continuous c ∧ ∀ e, ∃ e', (∀ z, π e' (s z) = s (π e z)) ∧ ∀ y y', j y' = e * j y * e⁻¹ → j (c y') = e' * j (c y) * e'⁻¹
end
def IsFiniteOverPurelyTranscendental₂ (K : Type) [Field K] [CharZero K] : Prop := #K ≤ 𝔠 ∧ ∃ T : Set K, AlgebraicIndependent ℚ ((↑) : T → K) ∧ FiniteDimensional (adjoin ℚ T) K
def MapActsOnSecondHomologyBy (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {g : ℕ} (a b : Fin g → Q) (c : Q → Q) (u : ℤ_[p]ˣ) : Prop :=
  ∀ l l' : Q →* Multiplicative ℤ_[p], Continuous l → Continuous l' → om p (c ∘ a) (c ∘ b) l l' = u * om p a b l l'
def LargeEigenvaluesLargeMultiplier : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (c : MulAut Y.Q) (ι : PadicAlgCl p →+* ℂ), Continuous c → (∃! u, MapActsOnSecondHomologyBy p Y.a Y.b c u) ∧ ∀ u, MapActsOnSecondHomologyBy p Y.a Y.b c u →
  (∀ α, ∀ l ∈ ContinuousTwistedCocycles (1 : Y.Q →* PadicAlgCl p), l ≠ 0 → l ∘ c = α • l → 1 < ‖ι α‖) → ¬ IsOfFinOrder u
def ForallUnramifiedProfiniteMap (T : ∀ (k Ω B : Type) [Field k] [CharZero k] [Field Ω] [Algebra k Ω] (F : IntermediateField k Ω) [Group B] [TopologicalSpace B] [Pf B], ((Ω ≃ₐ[F] Ω) →ₜ* B) → Prop) : Prop :=
  ∀ (k Ω B : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (F : IntermediateField k Ω) [Algebra.IsAlgebraic F Ω] (A : Finset Ω) [Group B] [TopologicalSpace B] [Pf B] (ρ : (Ω ≃ₐ[F] Ω) →ₜ* B),
    #k ≤ 𝔠 → F = adjoin k A → (∀ m : Ideal (integralClosure (Algebra.adjoin k (A : Set Ω)) Ω), m.IsMaximal → ∀ s : Ω ≃ₐ[F] Ω, (∀ y z : integralClosure (Algebra.adjoin k (A : Set Ω)) Ω, z.1 = s y → z - y ∈ m) → ρ s = 1) → T k Ω B F ρ
def GenericFibreSurjective : Prop := ForallUnramifiedProfiniteMap fun k _ _ _ _ _ _ F _ _ _ ρ => 2 ≤ Algebra.trdeg k F → ∃ v ∈ F, Transcendental k v ∧ ∀ g, ∃ g', ρ g' = ρ g ∧ ∀ z, IsAlgebraic k⟮v⟯ z → g' z = z
def CurveCaseImageFinitelyGenerated : Prop := ForallUnramifiedProfiniteMap fun k Ω _ _ _ _ _ F _ _ _ ρ => ∀ (p : ℕ) [Fact p.Prime], Algebra.trdeg k F = 1 → (∀ U : OpenSubgroup ρ.toMonoidHom.range, ∃ e, U.toSubgroup.index = p ^ e) → ∃ z : Ω, ∀ D : Subgroup (Ω ≃ₐ[F] Ω), IsClosed (D : Set (Ω ≃ₐ[F] Ω)) →
  (∀ g : Ω ≃ₐ[F] Ω, ∃ d ∈ D, d z = g z) → D.map ρ.toMonoidHom = ρ.toMonoidHom.range
def DiscHasNoDegreePCover : Prop := ∀ (p : ℕ) [Fact p.Prime] (k Ω B : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] (x z : Ω) [Algebra.IsAlgebraic k⟮x⟯ Ω] [IsAlgClosed Ω] [Group B] [TopologicalSpace B] [Pf B]
  (ρ : MulAction.stabilizer (Ω ≃ₐ[k⟮x⟯] Ω) z →ₜ* B) (N : Subgroup (Ω ≃ₐ[k⟮x⟯] Ω)) (O : ValuationSubring k) (R V : ValuationSubring Ω) (a : k), Transcendental k x → (∀ U : OpenSubgroup ρ.toMonoidHom.range, ∃ e, U.toSubgroup.index = p ^ e) → N = ρ.toMonoidHom.ker.map (Subgroup.subtype _) →
    O.valuation p = 1 → LiesOverGaussPoint O x R → (∀ g : Ω ≃ₐ[k⟮x⟯] Ω, ∃ d : Ω ≃ₐ[k⟮x⟯] Ω, SurfaceActionWeightCriterion.PreservesValuationSubring₃ d R ∧ d⁻¹ * g ∈ N) → V.comap (algebraMap k Ω) = O → a ∈ O → V.valuation (x - algebraMap k Ω a) < 1 →
    IsIntegral (Subring.closure (insert x (algebraMap k Ω '' O))) z → (∀ g : Ω ≃ₐ[k⟮x⟯] Ω, V.valuation (g z - z) < 1 → g z = z) →
    (∀ P a', IsPlaceTrivialOnConstants k P → O.valuation (a' - a) < 1 → P.valuation (x - algebraMap k Ω a') < 1 → ∀ s : Ω ≃ₐ[k⟮x⟯] Ω, IsInertiaMap P s → s ∈ N) → ∀ s : Ω ≃ₐ[k⟮x⟯] Ω, IsInertiaMap V s → s ∈ N
end ProPGrothendieck.IR.SingleIrreducibleLayer
