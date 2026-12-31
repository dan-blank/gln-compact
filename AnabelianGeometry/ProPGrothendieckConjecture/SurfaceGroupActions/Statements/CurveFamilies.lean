import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.GaussPoint
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SharpCountStatements
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Reduction.Transport

noncomputable section
namespace ProPGrothendieck.CurveFamilyReduction
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.NodalCurveReduction (CoordinatisedFunctionField IsResidueMap₂ Fa DiscTree₂ IsTreeOfFinset NodalCurve IsElementaryAbelianQuotient LiesOverFixingCoordinate MapsPlace MapsVertex MapsDirection)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord gen)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Pointwise Classical
section
variable {K L : Type} [Field K] [Field L]
def Ine (θ : L → L) (R : ValuationSubring L) : Prop := ∀ f ∈ R, R.valuation (θ f - f) < 1
def HasFiniteOrbits₂ (θ : RingAut L) : Prop := ∀ z, ∃ n ≠ 0, (θ ^ n) z = z
variable [Algebra K L] (O : ValuationSubring K) (𝒯 : DiscTree₂ K) (x : L)
def LiesOverDiscGaussPoint (j : 𝒯.I) (R : ValuationSubring L) : Prop := LiesOverGaussPoint O ((x - algebraMap K L (𝒯.c j)) / algebraMap K L (𝒯.ρ j)) R
def IsDirectionAt (R W : ValuationSubring L) : Prop := W < R ∧ ∀ a ∈ O, algebraMap K L a ∈ W
def Fr {Q : Type} [Group Q] (af : Q →* RingAut L) : Prop := ∀ j R W d, LiesOverDiscGaussPoint O 𝒯 x j R → IsDirectionAt O R W → PreservesValuationSubring₃ (af d) W → d = 1
variable {O 𝒯} in
def LiesOverDirection {k : Type} [Field k] {π : K → k} {M : CoordinatisedFunctionField K} (Φ : Fa O π M 𝒯.c 𝒯.ρ) (i : M.F → L) (R W : ValuationSubring L) (δ : Φ.GaussFamilyDirection) : Prop :=
  ∀ f, (i f ∈ R ↔ f ∈ Φ.R δ.1) ∧ (i f ∈ W ↔ f ∈ Φ.R δ.1 ∧ Φ.r δ.1 f ∈ δ.2.1)
end
def D1 (p : ℕ) (Γ : Type) [Group Γ] (r : ℤ) : Prop := p.Prime ∧ p ≠ 2 ∧ Finite Γ ∧ IsPGroup p Γ ∧ 0 < r ∧ ∃ m n : ℕ, IsElementaryAbelianQuotient p ⊥ (frattini Γ) ∧ IsElementaryAbelianQuotient p (frattini Γ) ⊤ ∧
  Nat.card (frattini Γ) = p ^ m ∧ Nat.card Γ = p ^ (m + n) ∧ r = p ^ m * (m - 2) ∧ (m : ℤ) - 2 = p ^ n * (n - 2)
def DirectionRestriction : Prop := NodalCurveReduction.ForAllGaussValuationFamilies fun K _ _ _ O π T _ N Ψ => ∀ (M : CoordinatisedFunctionField K) (Φ : Fa O π M T.c T.ρ) (i : M.F →ₐ[RatFunc K] N.F), ∃ (d : Ψ.GaussFamilyDirection → Φ.GaussFamilyDirection) (m : Ψ.GaussFamilyDirection → ℤ), d.Surjective ∧ ∀ ε, Φ.en (d ε) = Ψ.en ε ∧
  (∀ f, i f ∈ Ψ.R ε.1 ↔ f ∈ Φ.R (d ε).1) ∧ CoordinatisedFunctionField.e ε.2 = m ε * CoordinatisedFunctionField.e (d ε).2 ∧ (∀ f ∈ Φ.R (d ε).1, ord ε.2 (Ψ.r ε.1 (i f)) = m ε * ord (d ε).2 (Φ.r (d ε).1 f)) ∧ ∀ ε', Ψ.AreEdgeDirections ε ε' → Φ.AreEdgeDirections (d ε) (d ε')
def FixesCentresAndRadii {K : Type} [Field K] (T : DiscTree₂ K) (σ : RingAut K) : Prop := ∀ j, σ (T.c j) = T.c j ∧ σ (T.ρ j) = T.ρ j
def FreeEdgeActionFixesVertex : Prop := NodalCurveReduction.ForAllBaseFields fun k _ => ∀ p (X : NodalCurve k) (Γ : Type) [Group Γ] (A : X.Ac Γ), X.G.IsConnectedGraph → D1 p Γ X.G.eu → (∀ γ η, A.H γ η = η → γ = 1) →
  ∃ v, (∀ w, (∀ γ, A.V γ w = w) ↔ w = v) ∧ 2 * (X.G.g v : ℤ) - 2 = X.G.eu
def LevelFixedVertex : Prop := NodalCurveReduction.ForAllGaussValuationFamilies fun K k _ _ _ _ _ _ M Φ => ∀ p (Γ : Type) [Group Γ] (ρ : Γ →* (M.F ≃ₐ[RatFunc K] M.F)), D1 p Γ (2 * gen K M.F - 2) → (∀ γ P, MapsPlace (ρ γ).toRingEquiv P P → γ = 1) →
  (∀ γ (δ : Φ.GaussFamilyDirection), MapsDirection (ρ γ).toRingEquiv δ δ → γ = 1) → ∃ v : Φ.V, (∀ w : Φ.V, (∀ γ, MapsVertex (ρ γ).toRingEquiv w w) ↔ w = v) ∧ gen k (Φ.F v).F = gen K M.F
def SurfaceGroupQuotientExists : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p), (∃ N : OpenNormalSubgroup Y.Q, D1 p (Y.Q ⧸ N.toSubgroup) (N.toSubgroup.index * (2 * Y.g - 2)) ∧
    ∀ D : Subgroup Y.Q, IsClosed (D : Set Y.Q) → D ⊔ N.toSubgroup = ⊤ → D = ⊤) ∧ ∀ d ≠ (1 : Y.Q), ∃ (N : OpenSubgroup Y.Q) (h : d ∈ N) (l : N →* Multiplicative ℤ_[p]), Continuous l ∧ l ⟨d, h⟩ ≠ 1
def TowerLevelUnramified : Prop := SurfaceActionWeightCriterion.ForAllSurfaceTowers fun _ _ Y k _ _ _ T => ∀ (N : OpenSubgroup Y.Q) (M : CoordinatisedFunctionField k) (i : M.F →ₐ[k] T.KK), i.fieldRange = fx k T.af N → ∀ P : M.FunctionFieldPlace, (∀ (q : ℕ) r f, r ^ q = i f → (q : ℤ) ∣ ord P f) ∧
  ∀ d (θ : M.F ≃+* M.F), (∀ f, i (θ f) = T.af d (i f)) → MapsPlace θ P P → d ∈ N
def ForAllTowersWithDiscTree (S : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (k k₀ : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field k₀] [CharZero k₀] [IsAlgClosed k₀] (T : BranchedGaloisCover k Y.Q), ValuationSubring k → (k → k₀) → T.KK → DiscTree₂ k → Prop) : Prop :=
  SurfaceActionWeightCriterion.ForAllTowersWithValuation fun p _ Y k k₀ _ _ _ _ _ _ T O π x => ∀ 𝒯 B, IsTreeOfFinset O π 𝒯 B → IsUnramifiedOutside₄ x B → S p Y k k₀ T O π x 𝒯
def TowerLevelDirections : Prop := ForAllTowersWithDiscTree fun _ _ Y k _ _ _ _ _ _ _ T O π x 𝒯 => ∀ (N : OpenSubgroup Y.Q) (M : CoordinatisedFunctionField k) (i : M.F →ₐ[k] T.KK) (Φ : Fa O π M 𝒯.c 𝒯.ρ), i.fieldRange = fx k T.af N → i M.x = x →
  (∀ δ, ∃ R W, LiesOverDiscGaussPoint O 𝒯 x (Φ.i δ.1) R ∧ IsDirectionAt O R W ∧ LiesOverDirection Φ i R W δ) ∧ ∀ j R W, LiesOverDiscGaussPoint O 𝒯 x j R → IsDirectionAt O R W → (∃ δ, Φ.i δ.1 = j ∧ LiesOverDirection Φ i R W δ) ∧ (∀ z ∈ W, ∃ a ∈ O, W.valuation (z - algebraMap k _ a) < 1) ∧
    ∀ W' : ValuationSubring T.KK, (∀ f, i f ∈ W' ↔ i f ∈ W) → ∃ d ∈ N, ∀ z, T.af d z ∈ W' ↔ z ∈ W
def NoFiniteOrbitClass : Prop := ForAllTowersWithDiscTree fun _ _ Y k _ _ _ _ _ _ _ T O _ x 𝒯 => ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (σ : E →* RingAut k) (τ : E →* RingAut T.KK) (κ : E → MulAut Y.Q),
  (∀ e, PreservesValuationSubring₃ (σ e) O ∧ T.LiesOverWithActionFixing (σ e) (τ e) (κ e) ∅) → (∀ z, IsOpen {e | τ e z = z}) → (∀ y ≠ (1 : Y.Q), ∀ U : OpenSubgroup E, ∃ e ∈ U, ∀ q, κ e y ∉ Cyc (q * y * q⁻¹)) → Fr O 𝒯 x T.af
def HasLevelResidueMap {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {k k₀ : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field k₀] (T : BranchedGaloisCover k Y.Q) (O : ValuationSubring k) (π : k → k₀) (R : ValuationSubring T.KK) : Prop :=
  ∃ (N : OpenNormalSubgroup Y.Q) (M : CoordinatisedFunctionField k₀) (r : fx k T.af N.toSubgroup → M.F), IsResidueMap₂ (R.comap (algebraMap _ T.KK)) r ∧ (∀ a ∈ O, r (algebraMap k _ a) = M.κ (π a)) ∧ gen k₀ M.F = N.toSubgroup.index * (Y.g - 1) + 1
def HasReducedTower {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {k k₀ : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field k₀] [CharZero k₀] [IsAlgClosed k₀] (T : BranchedGaloisCover k Y.Q) (O : ValuationSubring k) (π : k → k₀) (R : ValuationSubring T.KK) : Prop :=
  ∃ (T₀ : BranchedGaloisCover k₀ Y.Q) (r : T.KK → T₀.KK), IsResidueMap₂ R r ∧ (∀ a ∈ O, r (algebraMap k _ a) = algebraMap k₀ _ (π a)) ∧ T₀.IsFreeOnPlacesWithGenus Y.g ∧ (∀ d, ∀ z ∈ R, r (T.af d z) = T₀.af d (r z)) ∧
    ∀ σ τ κ (σ₀ : k₀ → k₀), T.LiesOverWithActionFixing σ τ κ ∅ → PreservesValuationSubring₃ τ R → (∀ a ∈ O, π (σ a) = σ₀ (π a)) → ∃ τ₀, T₀.LiesOverWithActionFixing σ₀ τ₀ κ ∅ ∧ ∀ z ∈ R, τ₀ (r z) = r (τ z)
def FixedGaussPointExists : Prop := ForAllTowersWithDiscTree fun _ _ _ _ _ _ _ _ _ _ _ T O π x 𝒯 => Fr O 𝒯 x T.af → ∃ j R, LiesOverDiscGaussPoint O 𝒯 x j R ∧ (∀ R', LiesOverDiscGaussPoint O 𝒯 x j R' → ((∀ d, PreservesValuationSubring₃ (T.af d) R') ↔ R' = R)) ∧ HasLevelResidueMap T O π R
def StableValuationDirectionStatement : Prop := SurfaceActionWeightCriterion.ForAllTowersWithValuation fun _ _ _ _ _ _ _ _ _ _ _ T O π x => ∀ R, LiesOverGaussPoint O x R → (∀ d, PreservesValuationSubring₃ (T.af d) R) → (∀ W d, IsDirectionAt O R W → PreservesValuationSubring₃ (T.af d) W → d = 1) → HasLevelResidueMap T O π R → HasReducedTower T O π R
def ReducesToFullTower : Prop := ForAllTowersWithDiscTree fun _ _ _ _ _ _ _ _ _ _ _ T O π x 𝒯 => Fr O 𝒯 x T.af → ∃ j R, LiesOverDiscGaussPoint O 𝒯 x j R ∧ (∀ R', LiesOverDiscGaussPoint O 𝒯 x j R' → ((∀ d, PreservesValuationSubring₃ (T.af d) R') ↔ R' = R)) ∧ HasReducedTower T O π R
def FamilyHasCurveFibres : Prop := SurfaceActionWeightCriterion.ForAllSurfaceGroupSettings fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ c a => c → a
end ProPGrothendieck.CurveFamilyReduction
