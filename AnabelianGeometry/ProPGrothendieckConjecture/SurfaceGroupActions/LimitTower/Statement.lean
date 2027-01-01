import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.FullTowers
import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Statements

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.C
open Filter MvPolynomial Metric AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res ProPGrothendieck.SurfaceActionLimitTower.A Classical
open scoped Pointwise IntermediateField Matrix
abbrev dN (k : Type) {L Q : Type} [Field k] [Field L] [Algebra k L] [Group Q] (af : Q →* RingAut L) (N : Subgroup Q) (f : L) : ℕ := IntermediateField.relfinrank k⟮f⟯ (fx k af N)
section
variable {k K Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field K] [CharZero K] [IsAlgClosed K] [Group Q] [TopologicalSpace Q]
  (U : Ultrafilter ℕ) (μ : (ℕ → k) →+* K) (T : ℕ → BranchedGaloisCover k Q) {L : Type} [Field L] [Algebra K L] (af : Q →* RingAut L) (B : Subring (∀ l, (T l).KK)) (ν : B →+* L)
structure U0 : Prop where
  lin : ProfiniteSurfaceGroupLocal.Lin K af
  mem : ∀ f, f ∈ B ↔ ∃ (N : OpenSubgroup Q) (D : ℕ), ∀ᶠ l in U, f l ∈ fx k (T l).af N ∧ IntermediateField.relfinrank k⟮f l⟯ (fx k (T l).af N) ≤ D
  sur : Function.Surjective ν
  ker : ∀ f, ν f = 0 ↔ ∀ᶠ l in U, f.1 l = 0
  cst : ∀ (f : B) c, (∀ l, f.1 l = algebraMap k _ (c l)) → ν f = algebraMap K _ (μ c)
  eqv : ∀ (f f' : B) q, (∀ l, f'.1 l = (T l).af q (f.1 l)) → ν f' = af q (ν f)
  act : ∀ (f : B) q, (fun l => (T l).af q (f.1 l)) ∈ B
  lev : ∀ (f : B) (N : OpenSubgroup Q), ν f ∈ fx K af N ↔ ∃ D : ℕ, ∀ᶠ l in U, f.1 l ∈ fx k (T l).af N ∧ IntermediateField.relfinrank k⟮f.1 l⟯ (fx k (T l).af N) ≤ D
def UltraproductDegreeBound : Prop := ∀ (f : B) (N : OpenSubgroup Q) D, (∀ᶠ l in U, f.1 l ∈ fx k (T l).af N ∧ IntermediateField.relfinrank k⟮f.1 l⟯ (fx k (T l).af N) = D) → IntermediateField.relfinrank K⟮ν f⟯ (fx K af N) = D
end
section
variable (p : ℕ) [Fact p.Prime] (k K Q : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field K] [CharZero K] [IsAlgClosed K]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q))
def DegreesAndPolesOnLevel : Prop := ∀ (L : Type) [Field L] [Algebra k L] (af : Q →* RingAut L) (N : OpenSubgroup Q) (n : ℕ), ProfiniteSurfaceGroupLocal.Lin k af → IsFunctionFieldOfGenus k (fx k af N) n →
  (∀ f ∈ fx k af N, ∀ f' ∈ fx k af N, dN k af N (f + f') ≤ dN k af N f + dN k af N f' ∧ dN k af N (f * f') ≤ dN k af N f + dN k af N f') ∧
  (∀ f ∈ fx k af N, (dN k af N f = 0 ↔ ∃ c, algebraMap k L c = f) ∧ ∀ N' : OpenSubgroup Q, N' ≤ N → dN k af N f ≤ dN k af N' f ∧ dN k af N' f ≤ N'.toSubgroup.index * dN k af N f) ∧
  (∀ f : L, (∀ O : Place k L, f ∈ O.1) → ∃ c, algebraMap k L c = f) ∧ (∀ O : Place k L, ∀ f ∈ O.1, ∃ c : k, O.1.valuation (f - algebraMap k L c) < 1) ∧
  (∀ O O' : Place k L, (∀ f ∈ fx k af N, f ∈ O.1 ↔ f ∈ O'.1) ↔ ∃ d ∈ N, ProfiniteSurfaceGroupLocal.MapsPlaceTo af d O O') ∧
  (∀ (O : Place k L) (m : ℕ), 2 * n < m → ∃ f ∈ fx k af N, dN k af N f = m ∧ ∀ O' : Place k L, f ∉ O'.1 ↔ ∃ d ∈ N, ProfiniteSurfaceGroupLocal.MapsPlaceTo af d O O') ∧
  ∃ u ∈ fx k af N, ∃ v ∈ fx k af N, dN k af N u = 2 * n + 1 ∧ dN k af N v = 2 * n + 2 ∧ k⟮u, v⟯ = fx k af N
def ForAllUltrafilterTowers (S : Ultrafilter ℕ → ((ℕ → k) →+* K) → (ℕ → BranchedGaloisCover k Q) → Prop) : Prop := IsOddProPSurfaceGroup p a b → ∀ (U : Ultrafilter ℕ) (μ : (ℕ → k) →+* K) (T : ℕ → BranchedGaloisCover k Q), Function.Surjective μ →
  (∀ f, μ f = 0 ↔ ∀ᶠ l in U, f l = 0) → (∀ l, (T l).IsFreeOnPlacesWithGenus g) → S U μ T
def UTa : Prop := ForAllUltrafilterTowers p k K Q a b fun U μ T => ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (af : Q →* RingAut L) (B : _) (ν : _), U0 U μ T af B ν
def UTd : Prop := ForAllUltrafilterTowers p k K Q a b fun U μ T => ∀ (L : Type) [Field L] [Algebra K L] (af : Q →* RingAut L) B ν, U0 U μ T af B ν → UltraproductDegreeBound (K := K) U T af B ν ∧ ∀ N : OpenSubgroup Q, ∃ n, IsFunctionFieldOfGenus K (fx K af N) n
def FNa : Prop := ForAllGaloisExtensionsBy p k Q a b fun F E _ _ _ _ j π κ => ∀ (T : BranchedGaloisCover k Q) (Φ : E →* RingAut T.KK), (∀ e, T.LiesOverWithActionFixing (π e) (Φ e) (κ e) ∅) → (∀ q, Φ (j q) = T.af q) → (∀ z, IsOpen {e | Φ e z = z}) →
  ∀ (Ω : Type) [Field Ω] [Algebra F Ω] (ε : T.KK →+* Ω) (M : IntermediateField F Ω), (∀ c, ε (algebraMap k _ (algebraMap F k c)) = algebraMap F Ω c) →
    (∀ y, y ∈ M ↔ ∃ z, ε z = y ∧ ∀ e, Φ e z = z) → M.FG ∧ Algebra.trdeg F M = 1 ∧ algebraicClosure F M = ⊥
end
def allTowerFirstProperty₂ : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q], LinearSystemZeroSet k Q
def allTowerSecondProperty : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q], DegreesAndPolesOnLevel k Q
def allTowerPrimeProperty : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q)), DeepLevelsGeneratedByFormRatios p k Q a b
def allTowerFirstProperty : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q)), CommutingMapsTrivialOnLevel p k Q a b
def allTowerAction : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q)), TowerActionExists p k Q a b
def allTowerFiniteness : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q)), CurveGroupOfTowerAction p k Q a b
def allFiniteLevelExtension : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q)), FNa p k Q a b
def allUltraproductTowerBase : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
  (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q)), UltraproductTowerExists p k K Q a b
def allBoundedDegreeSequences : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
  (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q)), UTa p k K Q a b
def allUltraproductLevelDegree : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
  (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q)), UTd p k K Q a b
end ProPGrothendieck.SurfaceActionLimitTower.C
