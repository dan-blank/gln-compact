import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OuterActionOfCurve
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.CurveFamilies
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmallSetStatements
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.InvariantValuation

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionThirdCase
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
structure Ba {p : ℕ} [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (E : Type) [Group E] [TopologicalSpace E] (j : Y.Q →* E) (κ : E →* MulAut Y.Q) where
  (K k N : Type)
  [f0 : Field K] [f1 : Field k] [f2 : Field N] [a1 : Algebra K k] [a2 : Algebra K N] [cz : CharZero k] [cl : IsAlgClosed k] [al : Algebra.IsAlgebraic K k]
  Φ : E →* (N ≃ₐ[K] N)
  d : ℕ
  t : Fin d → N
  S : Finset N
  x : CoordinateIntegralClosure K t →ₐ[K] k
  tb : IsTranscendenceBasis K t
  fix : ∀ z, (∀ e, Φ e z = z) ↔ z ∈ adjoin K (Set.range t ∪ S)
  opn : ∀ z, IsOpen {e | Φ e z = z}
  trivialOnSurfaceGroup : ∀ q, Φ (j q) = 1
  un : ∀ m : Ideal (CoordinateIntegralClosure K t), m ≠ ⊤ → ∀ e, (∀ y z : CoordinateIntegralClosure K t, z.1 = Φ e y → z - y ∈ m) → ∃ q, κ e = MulAut.conj q
attribute [instance] Ba.f0 Ba.f1 Ba.f2 Ba.a1 Ba.a2 Ba.cz Ba.cl Ba.al
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {E : Type} [Group E] [TopologicalSpace E] {j : Y.Q →* E} {κ : E →* MulAut Y.Q} (W : Ba Y E j κ)
def Ba.CurveActionAgreesNearIdentity {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (i : W.N →+* Ω) (P : RingAut Ω → Prop) : Prop := ∃ (T : BranchedGaloisCover Ω Y.Q) (B : Finset T.KK) (C : Finset Ω), T.IsFreeOnPlacesWithGenus Y.g ∧ adjoin Ω B = fx Ω T.af ⊤ ∧
  ∀ (s : RingAut Ω) e, P s → (∀ z ∈ C, s z = z) → (∀ z, s (i z) = i (W.Φ e z)) → ∃ τ, T.LiesOverWithActionFixing s τ (κ e) B
def Ba.HoldsForAllEmbeddings : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (i : W.N →+* Ω), W.CurveActionAgreesNearIdentity i fun _ => True
def Ba.IsPadicBaseChange (ι : W.k →+* Qb p) {Z : Ac Y} (V : HigherBaseExtension Z) (i : W.N →+* V.Ω) (y : RationalPoints₂ (Qb p) V.t) : Prop := (∀ c, i (algebraMap W.K _ c) = algebraMap (Qb p) _ (ι (algebraMap W.K _ c))) ∧
  Set.range V.t = i '' Set.range W.t ∧ (∀ (a : CoordinateIntegralClosure W.K W.t) (b : CoordinateIntegralClosure (Qb p) V.t), b.1 = i a → y b = ι (W.x a)) ∧ ∀ e, ∃ a, (∀ z, V.π e (i z) = i (W.Φ a z)) ∧ Z.κ e = κ a
variable {Z : Ac Y} (V : HigherBaseExtension Z) [CharZero V.Ω]
end
def ForAllSurfaceExtensionData (T : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (E : Type) [Group E] [TopologicalSpace E] (j : Y.Q →* E) (κ : E →* MulAut Y.Q), Ba Y E j κ → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (j : Y.Q →* E) κ W,
    Continuous j → Function.Injective j → (∀ e q, j (κ e q) = e * j q * e⁻¹) → T p Y E j κ W
def ForAllGaloisActions (T : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (k F E : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra F k] [Group E] [TopologicalSpace E], (E →* (k ≃ₐ[F] k)) → (E →* MulAut Y.Q) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (k : Type) [Field k] [CharZero k] [IsAlgClosed k], SurfaceActionLimitTower.C.ForAllGaloisExtensionsBy p k Y.Q (tp Y.a) (tp Y.b) fun F E _ _ _ _ _ π κ => T p Y k F E π κ
def SubPadicFinitelyGenerated : Prop := ∀ (p : ℕ) [Fact p.Prime] (K F : Type) [Field K] [Field F] [Algebra K F], IsSubPadic p K → (⊤ : IntermediateField K F).FG → IsSubPadic p F
def FieldOfDefinitionStatement : Prop := SurfaceActionWeightCriterion.ForAllSurfaceTowers fun p _ Y k _ _ _ T => Nonempty (k →+* Qb p) → ∀ B : Finset T.KK, ∃ C : Finset k, ∀ (k₀ : Type) [Field k₀] [CharZero k₀] [IsAlgClosed k₀] (ι : k₀ →+* k), (∀ a ∈ C, a ∈ ι.range) →
  ∃ (T₀ : BranchedGaloisCover k₀ Y.Q) (J : _), T₀.Ext ι T J ∧ T₀.IsFreeOnPlacesWithGenus Y.g ∧ (∀ z ∈ B, z ∈ J.range) ∧ ∀ (s₀ : k₀ ≃+* k₀) (s : k ≃+* k) τ κ, (∀ a, ι (s₀ a) = s (ι a)) → T.LiesOverWithActionFixing s τ κ ∅ → ∃ τ₀, T₀.LiesOverWithActionFixing s₀ τ₀ κ ∅ ∧ ∀ z, J (τ₀ z) = τ (J z)
def OpenSubgroupExtension : Prop := ForAllGaloisActions fun p _ Y k F _ _ _ _ _ _ _ _ π κ => IsSubPadic p F → ∀ (T : BranchedGaloisCover k Y.Q) (C : Finset k), T.IsFreeOnPlacesWithGenus Y.g → (∀ e, (∀ z ∈ C, π e z = z) → ∃ τ, T.LiesOverWithActionFixing (π e) τ (κ e) ∅) → ∀ e, ∃ τ, T.LiesOverWithActionFixing (π e) τ (κ e) ∅
def B0 : Prop := ForAllSurfaceExtensionData fun p _ _ _ _ _ _ _ W => ∀ ι : W.k →+* Qb p, ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra (Qb p) Ω) (_ : IsAlgClosed Ω) (i : W.N →+* Ω) (y : RationalPoints₂ (Qb p) (i ∘ W.t)), IsTranscendenceBasis (Qb p) (i ∘ W.t) ∧
  (∀ c, i (algebraMap W.K _ c) = algebraMap (Qb p) _ (ι (algebraMap W.K _ c))) ∧ (∀ (a : CoordinateIntegralClosure W.K W.t) (b : CoordinateIntegralClosure (Qb p) (i ∘ W.t)), b.1 = i a → y b = ι (W.x a)) ∧
  ∀ s : RingAut Ω, (∀ z ∈ adjoin W.K (Set.range W.t ∪ W.S), s (i z) = i z) → ∃ e, ∀ z, s (i z) = i (W.Φ e z)
def GeneralPointExists : Prop := ∀ (k Ω : Type) [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] d (t : Fin d → Ω) (B : Finset Ω), IsTranscendenceBasis k t → 0 ∉ B →
  ∃ x : RationalPoints₂ k t, ∀ b ∈ B, ∃ v w : CoordinateIntegralClosure k t, b * v = w ∧ x v ≠ 0 ∧ x w ≠ 0
def D2 : Prop := ForAllSurfaceExtensionData fun _ _ _ _ _ _ _ _ W => ∀ (k Ω : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω] (i : W.N →+* k) n (u : Fin n → Ω), IsTranscendenceBasis k u →
  (W.CurveActionAgreesNearIdentity ((algebraMap k Ω).comp i) fun _ => True) → W.CurveActionAgreesNearIdentity i fun _ => True
end ProPGrothendieck.OpenSubgroupCriterionThirdCase
