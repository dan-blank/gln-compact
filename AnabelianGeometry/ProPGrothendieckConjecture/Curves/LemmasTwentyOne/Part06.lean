import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part04
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.U.V ProPGrothendieck.CurveTowers.U.N Multiplicative Finset
open ProPGrothendieck.CurveTowers.A.P (Su IsModelSubfield)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {Y : Su p} (T : BranchedGaloisCover (Qb p) Y.Q)
def mv (d : Y.Q) (V : ValuationSubring T.KK) : ValuationSubring T.KK := V.comap (T.af d).symm.toRingHom
def PlaceRelationOverLayer (U : Subgroup Y.Q) (V V' : ValuationSubring T.KK) : Prop := ∃ d ∈ U, mv T d V = V'
def IsUnramifiedAtPlace (y : T.KK) (V : ValuationSubring T.KK) : Prop := ∀ d, mv T d V = V → T.af d y = y
def EllipticElementCondition (a : T.KK) : Prop := ∃ c, a = algebraMap (Qb p) _ c
variable (t t' : Y.Q →* Multiplicative ℤ_[p])
def IsUnramifiedClassBasis : Prop := IsFunctionFieldOfGenus (Qb p) (fx (Qb p) T.af ⊤) 1 ∧ Continuous t ∧ Continuous t' ∧ Function.Surjective (t.prod t') ∧ t.ker ⊓ t'.ker = (Subgroup.closure {d | ∃ V, IsPlaceTrivialOnConstants (Qb p) V ∧ mv T d V = V}).topologicalClosure
def TowerLevelSubgroup (a k : ℕ) : Subgroup Y.Q := (Ideal.span {(p : ℤ_[p]) ^ a}).toAddSubgroup.toSubgroup.comap t ⊓ (Ideal.span {(p : ℤ_[p]) ^ k}).toAddSubgroup.toSubgroup.comap t'
structure El where
  D : Derivation (Qb p) T.KK T.KK
  O : ValuationSubring T.KK
  E : Fin 3 → ValuationSubring T.KK
  x : Subgroup Y.Q → T.KK
  (u w : Subgroup Y.Q → ValuationSubring T.KK → Qb p)
variable {T} (e : El T) (U : Subgroup Y.Q)
def El.y : T.KK := e.D (e.x U) / 2
def El.f : Cubic (Qb p) := ⟨1, -e.u U (e.E 1) - e.u U (e.E 2), e.u U (e.E 1) * e.u U (e.E 2), 0⟩
open Classical in
def El.φ (V : ValuationSubring T.KK) : T.KK := if PlaceRelationOverLayer T U e.O V then 0 else ph (e.x U) (e.y U) (algebraMap _ _ (e.u U V)) (algebraMap _ _ (e.w U V))
def El.EllipticSubgroupCondition (K : Subgroup Y.Q) : Prop := IsPlaceTrivialOnConstants (Qb p) e.O ∧ (∀ d a, e.D (T.af d a) = T.af d (e.D a)) ∧ ∀ U : OpenSubgroup Y.Q, K ≤ U → adjoin (Qb p) {e.x U, e.y U} = fx (Qb p) T.af U ∧ LiesOnCubicCurve ((e.f U).map (algebraMap _ _)) (e.x U) (e.y U) ∧
  e.x U ∉ e.O ∧ e.u U (e.E 0) = 0 ∧ (∀ i, IsPlaceTrivialOnConstants (Qb p) (e.E i) ∧ ¬ PlaceRelationOverLayer T U e.O (e.E i)) ∧ ∀ V, IsPlaceTrivialOnConstants (Qb p) V → ¬ PlaceRelationOverLayer T U e.O V → V.valuation (e.x U - algebraMap _ _ (e.u U V)) < 1 ∧ V.valuation (e.y U - algebraMap _ _ (e.w U V)) < 1
end
def ForAllEllipticLayerModels (R : ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q), (_ _ : Y.Q →* Multiplicative ℤ_[p]) → El T → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q) t t' (e : El T), IsUnramifiedClassBasis T t t' → e.EllipticSubgroupCondition (t.ker ⊓ t'.ker) → R p Y T t t' e
def ForAllEllipticModels (R : ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q), El T → Subgroup Y.Q → Prop) : Prop := ForAllEllipticLayerModels fun p _ Y T t t' e => ∀ U : OpenSubgroup Y.Q, t.ker ⊓ t'.ker ≤ U → R p Y T e U.toSubgroup
def W2 : Prop := ForAllEllipticModels fun p _ _ T e U => (∀ u w, LiesOnCubicCurve (e.f U) u w ↔ ∃ V, IsPlaceTrivialOnConstants (Qb p) V ∧ ¬ PlaceRelationOverLayer T U e.O V ∧ e.u U V = u ∧ e.w U V = w) ∧
  (∀ V V', IsPlaceTrivialOnConstants (Qb p) V → IsPlaceTrivialOnConstants (Qb p) V' → ¬ PlaceRelationOverLayer T U e.O V → ¬ PlaceRelationOverLayer T U e.O V' → (PlaceRelationOverLayer T U V V' ↔ e.u U V = e.u U V' ∧ e.w U V = e.w U V')) ∧ ∀ d, (∀ V, IsPlaceTrivialOnConstants (Qb p) V → (PlaceRelationOverLayer T U V (mv T d V) ↔ d ∈ U) ∧ EllipticElementCondition T (T.af d (e.φ U V) - e.φ U (mv T d V) + e.φ U (mv T d e.O))) ∧
    (d ∉ U → ∀ V, V = mv T d e.O → e.u U (mv T d⁻¹ e.O) = e.u U V ∧ e.w U (mv T d⁻¹ e.O) = -e.w U V ∧ T.af d (e.x U) = e.φ U V ^ 2 - e.x U - algebraMap _ _ (e.u U V + (e.f U).b) ∧ T.af d (e.y U) = -e.y U - e.φ U V * (T.af d (e.x U) - e.x U))
def W3 : Prop := ForAllEllipticModels fun p _ _ T e U => ∀ d n U', n ≠ 0 → (∀ i, d ^ i ∈ U ↔ n ∣ i) → U' = U ⊔ Subgroup.zpowers d → EllipticElementCondition T (∑ i ∈ range n, T.af (d ^ i) (e.x U) - e.x U') ∧
  ∏ i ∈ range n, T.af (d ^ i) (e.y U) = (∏ i ∈ Ico 1 n, e.w U (mv T (d ^ i) e.O)) • e.y U' ∧ ∀ V, IsPlaceTrivialOnConstants (Qb p) V → EllipticElementCondition T (∑ i ∈ range n, T.af (d ^ i) (e.φ U V) - e.φ U' V) ∧ (¬ PlaceRelationOverLayer T U' e.O V →
    ∏ i ∈ range n, (T.af (d ^ i) (e.x U) - algebraMap _ _ (e.u U V)) = (∏ i ∈ Ico 1 n, (e.u U (mv T (d ^ i) e.O) - e.u U V)) • (e.x U' - algebraMap _ _ (e.u U' V)))
def BestShiftCoordinate : Prop := F.ForAllDerivationFields fun p _ F _ _ v D L => ∀ s (f : Cubic (Qb p)) (x y : F), IsSmoothWithCoordinate v D L s → LiesOnCubicCurve (f.map (algebraMap _ _)) x y → adjoin (Qb p) {x, y} = L → ∃ a b : Qb p, IsSmoothWithCoordinate v D L (b⁻¹ • (x - algebraMap (Qb p) F a)) ∧ (∀ c : Qb p, ‖b‖ ≤ v (x - algebraMap (Qb p) F c)) ∧
  ∀ (B : ℝ) u w, 1 ≤ B → v x ≤ B → ‖f.b‖ ≤ B → ‖f.c‖ ≤ B → ‖f.d‖ ≤ B → LiesOnCubicCurve f u w → ∃ c : Qb p, v (ph x y (algebraMap _ _ u) (algebraMap _ _ w) - algebraMap _ _ c) * ‖b‖ ≤ B ^ 2
section
variable {p : ℕ} [Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} (t t' : Y.Q →* Multiplicative ℤ_[p]) (e : El T) (v : AbsoluteValue T.KK ℝ) (ζ α : ℕ → Qb p)
def PeriodApproximationCondition (c : Qb p) (r : ℝ) : Prop := IsLeadApproximation T v e.D ζ (t.comp (⊤ : Subgroup _).subtype) (algebraMap _ _ c) r
def TendsToPeriod : Prop := (∃ s, IsSmoothWithCoordinate v e.D (fx _ T.af ⊤) s) ∧ α 0 ≠ 0 ∧ ∀ a, ‖α a‖ = ‖α 0‖ * p ^ a ∧ PeriodApproximationCondition t e v ζ (p ^ a * α a) (‖α 0‖ / p ^ (a + 1))
def us (k : ℕ) (V : ValuationSubring T.KK) (a : ℕ) : Qb p := e.u (TowerLevelSubgroup t t' a k) V / α a ^ 2
def ws (k : ℕ) (V : ValuationSubring T.KK) (a : ℕ) : Qb p := e.w (TowerLevelSubgroup t t' a k) V / α a ^ 3
def AreApartOnHighLevels (k : ℕ) (V V' : ValuationSubring T.KK) : Prop := IsPlaceTrivialOnConstants (Qb p) V ∧ IsPlaceTrivialOnConstants (Qb p) V' ∧ ∀ᶠ a in atTop, ¬ PlaceRelationOverLayer T (TowerLevelSubgroup t t' a k) V V'
end
end ProPGrothendieck.CurveTowers.U.W
