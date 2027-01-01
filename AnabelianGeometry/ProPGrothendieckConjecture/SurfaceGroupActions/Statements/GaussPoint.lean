import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart02
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.FullTowers

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence Polynomial
open ProPGrothendieck.NodalCurveReduction (CoordinatisedFunctionField IsResidueMap₂ Fa)
open scoped Pointwise Matrix Classical
instance fmZero {p : ℕ} [Fact p.Prime] (X : ClosedCurveField p) : CharZero X.Ω := charZero_of_injective_algebraMap (algebraMap ℚ_[p] X.Ω).injective
section
variable {k L : Type} [Field k] [Field L] [Algebra k L]
def LiesOverGaussPoint (O : ValuationSubring k) (x : L) (R : ValuationSubring L) : Prop := (∀ a, algebraMap k L a ∈ R ↔ a ∈ O) ∧ ∀ a ∈ O, R.valuation (x - algebraMap k L a) = 1
def PreservesValuationSubring₃ (τ : L → L) (R : ValuationSubring L) : Prop := ∀ z, τ z ∈ R ↔ z ∈ R
def IsUnramifiedOutside₄ (x : L) (B : Finset k) : Prop := Transcendental k x ∧ ∀ P : Place k L, ∀ a ∉ B, P.1.valuation (x - algebraMap k L a) < 1 → ∀ z, P.1.valuation z < 1 → P.1.valuation z ≤ P.1.valuation (x - algebraMap k L a)
end
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p}
abbrev ClosedProPSurfaceGroup.ContinuousPadicHom (Y : ClosedProPSurfaceGroup p) : Type := {l : Y.Q →* Multiplicative ℤ_[p] // Continuous l}
def ClosedProPSurfaceGroup.C1 (Y : ClosedProPSurfaceGroup p) (D : Set Y.Q) : Prop := ∀ l m : Y.ContinuousPadicHom, (∀ d ∈ D, l.1 d = 1 ∧ m.1 d = 1) → ∃ u v : ℤ_[p], (u ≠ 0 ∨ v ≠ 0) ∧ ∀ q, u * (l.1 q).toAdd + v * (m.1 q).toAdd = 0
variable (Z : Ac Y) {X : ClosedCurveField p} (π : Z.E →* X.Au)
def Ac.ActsOnTowerOverBase (T : BranchedGaloisCover X.Ω Y.Q) (Φ : Z.E →* RingAut T.KK) : Prop := T.IsFreeOnPlacesWithGenus Y.g ∧ (∀ e, T.LiesOverWithActionFixing (π e) (Φ e) (Z.κ e) ∅) ∧ (∀ q, Φ (Z.j q) = T.af q) ∧ (∀ z, IsOpen {e | Φ e z = z}) ∧
  π.ker = Z.j.range ∧ Z.pr = X.res.comp π
def Ac.HasOpenImage₂ : Prop := ∃ N : ℕ, ∀ u v : Fin Y.g → Y.Q, (∀ l m : Y.ContinuousPadicHom, om p u v l.1 m.1 = om p Y.a Y.b l.1 m.1) → (∀ (l : Y.ContinuousPadicHom) i, (p : ℤ_[p]) ^ N ∣ (l.1 (u i / Y.a i)).toAdd ∧ (p : ℤ_[p]) ^ N ∣ (l.1 (v i / Y.b i)).toAdd) →
  ∃ e, Z.pr e = 1 ∧ ∀ (l : Y.ContinuousPadicHom) i, l.1 (Z.κ e (Y.a i)) = l.1 (u i) ∧ l.1 (Z.κ e (Y.b i)) = l.1 (v i)
end
def ForAllSurfaceTowers (S : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (k : Type) [Field k] [CharZero k] [IsAlgClosed k], BranchedGaloisCover k Y.Q → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (T : BranchedGaloisCover k Y.Q), T.IsFreeOnPlacesWithGenus Y.g → S p Y k T
def ForAllTowersWithValuation (S : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (k k₀ : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field k₀] [CharZero k₀] [IsAlgClosed k₀] (T : BranchedGaloisCover k Y.Q), ValuationSubring k → (k → k₀) → T.KK → Prop) : Prop :=
  ForAllSurfaceTowers fun p _ Y k _ _ _ T => ∀ (k₀ : Type) [Field k₀] [CharZero k₀] [IsAlgClosed k₀] O (π : k → k₀) x, IsResidueMap₂ O π → x ∈ fx k T.af ⊤ → S p Y k k₀ T O π x
def V0 : Prop := NodalCurveReduction.ForAllGaussFamilies fun K k _ _ _ _ M _ _ _ Φ => ∀ v, (∀ γ : M.F ≃ₐ[RatFunc K] M.F, (∀ f ∈ Φ.R v, (Φ.R v).valuation (γ f - f) < 1) → γ = 1) ∧
  (IsGalois (RatFunc K) M.F → {γ : M.F ≃ₐ[RatFunc K] M.F | PreservesValuationSubring₃ γ (Φ.R v)}.ncard = (Φ.F v).deg ∧ IsGalois (RatFunc k) (Φ.F v).F ∧
    ∀ f ∈ Φ.R v, (∀ γ : M.F ≃ₐ[RatFunc K] M.F, PreservesValuationSubring₃ γ (Φ.R v) → γ f = f) → Φ.r v f ∈ (algebraMap (RatFunc k) _).range)
def V1 : Prop := NodalCurveReduction.ForAllValuationResidueMaps fun K k _ _ O π => ∀ (M : CoordinatisedFunctionField K) (B : Finset K) (Φ : Fa O π M (fun _ : Unit => 0) fun _ => 1), (∀ b ∈ B, b ∈ O) → Set.InjOn π B → M.IsEtaleOutside B →
  Subsingleton Φ.V ∧ ∀ v, (Φ.F v).deg = M.deg ∧ FunctionFieldAdelesRiemannRoch.gen k (Φ.F v).F = FunctionFieldAdelesRiemannRoch.gen K M.F ∧ (Φ.F v).IsEtaleOutside (insert 0 (B.image π))
def TowerUnramifiedOutside₂ : Prop := ForAllSurfaceTowers fun _ _ _ k _ _ _ T => ∀ (x : fx k T.af ⊤) (B : Finset k), IsUnramifiedOutside₄ x B → IsUnramifiedOutside₄ x.1 B
def TowerLevelFields : Prop := ForAllSurfaceTowers fun _ _ Y k _ _ _ T => ∀ x ∈ fx k T.af ⊤, Transcendental k x → ∀ N : OpenSubgroup Y.Q, ∃ (M : CoordinatisedFunctionField k) (i : M.F →ₐ[k] T.KK), i.fieldRange = fx k T.af N ∧ i M.x = x ∧
  FunctionFieldAdelesRiemannRoch.gen k M.F = N.toSubgroup.index * (Y.g - 1) + 1 ∧ M.deg = N.toSubgroup.index * relfinrank k⟮x⟯ (fx k T.af ⊤) ∧ (∀ P : M.FunctionFieldPlace, CoordinatisedFunctionField.e P ≤ relfinrank k⟮x⟯ (fx k T.af ⊤)) ∧ ∀ B, IsUnramifiedOutside₄ x B → M.IsEtaleOutside B
def GaussPointExtension : Prop := ForAllTowersWithValuation fun _ _ Y k _ _ _ _ _ _ _ T O _ x => (Transcendental k x → ∃ R, LiesOverGaussPoint O x R) ∧ ∀ R, LiesOverGaussPoint O x R → Transcendental k x ∧ LiesOverGaussPoint O x⁻¹ R ∧ (∀ d, (∀ z ∈ R, R.valuation (T.af d z - z) < 1) → d = 1) ∧
  ∀ (N : OpenSubgroup Y.Q) (R' : ValuationSubring T.KK), (∀ z ∈ fx k T.af N, z ∈ R' ↔ z ∈ R) → ∃ d ∈ N, ∀ z, T.af d z ∈ R' ↔ z ∈ R
def TowerReduction₃ : Prop := ForAllTowersWithValuation fun _ _ Y k k₀ _ _ _ _ _ _ T O π x => ∀ B : Finset k, IsUnramifiedOutside₄ x B → (∀ b ∈ B, b ∈ O) → Set.InjOn π B → ∃ (R : _) (T₀ : BranchedGaloisCover k₀ Y.Q) (r : T.KK → T₀.KK), (∀ R', LiesOverGaussPoint O x R' ↔ R' = R) ∧ IsResidueMap₂ R r ∧
  (∀ a ∈ O, r (algebraMap k _ a) = algebraMap k₀ _ (π a)) ∧ T₀.IsFreeOnPlacesWithGenus Y.g ∧ ∀ d, ∀ z ∈ R, r (T.af d z) = T₀.af d (r z)
def OO : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (Z : Ac Y) (e : Fin (2 * Y.g + 1) → Z.E) (ε : _ → ℤˣ), (∀ e, Z.H2 e) → ∏ i, ε i = -1 → (∀ (l : Y.ContinuousPadicHom) q, l.1 (Z.κ (List.ofFn e).prod q) = l.1 q) →
  (∀ i, Z.pr (e i) = 1 ∧ ∃ D, Y.C1 D ∧ ∀ l : Y.ContinuousPadicHom, ∀ d ∈ D, l.1 (Z.κ (e i) d) = l.1 d ^ (ε i : ℤ)) → Z.HasOpenImage₂
def HyperellipticCurveExists : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (g : ℕ) (B : Finset k), B.card = 2 * g + 1 → 0 ∉ B → ∃ (M : Type) (_ : Field M) (_ : Algebra k M) (x y : M), IsFunctionFieldOfGenus k M g ∧ y ≠ 0 ∧
  y ^ 2 = ∏ b ∈ B, (x - algebraMap k M b) ∧ k⟮x, y⟯ = ⊤ ∧ Module.finrank k⟮x⟯ M = 2 ∧ IsUnramifiedOutside₄ x B ∧ IsUnramifiedOutside₄ x⁻¹ (insert 0 (B.image (·⁻¹))) ∧
  ∀ (σ : k ≃+* k) (u : ℤˣ), (∀ b ∈ B, σ b = b) → ∃ θ : RingAut M, (∀ a, θ (algebraMap k M a) = algebraMap k M (σ a)) ∧ θ x = x ∧ θ y = (u : ℤ) • y
def G0 : Prop := NodalCurveReduction.FunctionAndNormValues₂ ∧ NodalCurveReduction.GaussFamilyFirstStatement ∧ NodalCurveReduction.GaussValueGroupApproximation ∧ NodalCurveReduction.GaussValuationsDefectless ∧ NodalCurveReduction.RegionValuesAndResidues ∧ NodalCurveReduction.CharacterMultisetStatement ∧ NodalCurveReduction.ReductionCountFormula ∧ NodalCurveReduction.ConnectednessStatement
end ProPGrothendieck.SurfaceActionWeightCriterion
