import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part02

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.R AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative
open ProPGrothendieck.CurveTowers.M (HasConjugateTails)
open ProPGrothendieck.CurveTowers.C (LocalFieldPairCondition)
open AbsoluteGrothendieck.L0 (Qb)
structure Su (p : ℕ) [Fact p.Prime] where
  Q : Type
  [q1 : Group Q] [q2 : TopologicalSpace Q] [q3 : IsTopologicalGroup Q] [q4 : CompactSpace Q] [q5 : T2Space Q] [q6 : TotallyDisconnectedSpace Q]
  g : ℕ
  nn : Subgroup Q → ℕ
  odd : p ≠ 2
  pro : ∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e
  sf : (∀ O, 2 ≤ nn O) ∧ Subgroup.center Q = ⊥ ∧ ∃ s : Finset Q, Dense (Subgroup.closure (s : Set Q) : Set Q)
attribute [instance] Su.q1 Su.q2 Su.q3 Su.q4 Su.q5 Su.q6
section
variable {p : ℕ} [Fact p.Prime] {Y : Su p} (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK)
def CentralizerFixesRootsOfUnity : Prop := ∀ σ : RingAut T.KK, (∀ q, Commute σ (T.af q)) → ∀ (c : T.KK) k, c ^ p ^ k = 1 → σ c = c
def DistinguishedElements : Set Y.Q := {d | ∀ a, v a ≤ 1 → v (T.af d a - a) < 1}
def IsOrdinaryFrame (x : T.KK) (O : Subgroup Y.Q) : Prop := Gd v D (fx (Qb p) T.af O) x ∧ (∀ d a, v (T.af d a) = v a) ∧ (∀ U : OpenSubgroup Y.Q, DistinguishedElements T v ⊆ U → Gd v D (fx (Qb p) T.af U) x) ∧
  (∀ S : OpenSubgroup Y.Q, (∀ q, ∃ s ∈ S, s⁻¹ * q ∈ DistinguishedElements T v) → ∃ t : Y.Q →* Y.Q, IsRetractionOfRank Y.g t ∧ (t.ker : Set Y.Q) = DistinguishedElements T v ∧ t.range ≤ S) ∧ (∀ W d, IsSpecialFibrePoint₂ p v W → (∀ a, T.af d a ∈ W ↔ a ∈ W) → d ∈ DistinguishedElements T v) ∧
  ∀ (σ : RingAut T.KK) f, (∀ q, Commute σ (T.af q)) → (∀ a, v (σ a) = v a) → (∀ a, v a ≤ 1 → v (σ a - T.af f a) < 1) → f ∈ DistinguishedElements T v
def IsModelSubfield (N : Subfield T.KK) : Prop := (∃ B : Finset T.KK, N = Subfield.closure (B ∪ Set.range fun c : ℚ_[p] => algebraMap (Qb p) _ (algebraMap _ _ c))) ∧ adjoin (Qb p) (N : Set T.KK) = fx _ T.af ⊤ ∧ Normal N T.KK
end
def ForAllCoversWithEndomorphism (R : ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q), AbsoluteValue T.KK ℝ → Derivation (Qb p) T.KK T.KK → (ℕ → Qb p) → (Y.Q →* Y.Q) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) D (ζ : ℕ → Qb p) t x, IsNonarchimedean v → (∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) → (∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) →
    IsRetractionOfRank Y.g t → (∀ d a, v (T.af d a) = v a) → (∀ d, t d = 1 ↔ ∀ a, v a ≤ 1 → v (T.af d a - a) < 1) → IsSmoothWithCoordinate v D (fx _ T.af ⊤) x → D x = 1 → R p Y T v D ζ t
def LayersAreSmooth : Prop := ForAllCoversWithEndomorphism fun _ _ Y T v D _ t => (∀ d a, D (T.af d a) = T.af d (D a)) ∧ ∀ O : OpenSubgroup Y.Q, (∃ s, IsSmoothWithCoordinate v D (fx _ T.af O) s) ∧ ∀ O' ≤ O, O.toSubgroup ⊓ t.ker ≤ O' → ∀ s, IsSmoothWithCoordinate v D (fx _ T.af O) s → IsSmoothWithCoordinate v D (fx _ T.af O') s
def OrdinaryKummerFormExists : Prop := ForAllCoversWithEndomorphism fun p _ Y T v D ζ t => ∀ (O : OpenSubgroup Y.Q) (e : O.toSubgroup →* Multiplicative ℤ_[p]) s m, Continuous e → IsSmoothWithCoordinate v D (fx _ T.af O) s → (∃ y, Km T ζ e m y) ∧ ∀ r, (∀ y, Km T ζ e m y → v (p ^ m * D s) < r → IsLeadApproximation T v D ζ e (p ^ m * D y / y) r) ∧
  ((∀ d : O.toSubgroup, t d = 1 → e d = 1) → 0 < r → IsLeadApproximation T v D ζ e 0 r)
def ForAllCoversWithDerivation (R : ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q), AbsoluteValue T.KK ℝ → Derivation (Qb p) T.KK T.KK → T.KK → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) D x,
  CentralizerFixesRootsOfUnity T → IsNonarchimedean v → (∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) → x ∈ fx (Qb p) T.af ⊤ → D x = 1 → R p Y T v D x
def ForAllCoverLayers (R : ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q), AbsoluteValue T.KK ℝ → Derivation (Qb p) T.KK T.KK → T.KK → Subgroup Y.Q → IntermediateField (Qb p) T.KK → Prop) : Prop :=
  ForAllCoversWithDerivation fun p _ Y T v D x => ∀ O : OpenSubgroup Y.Q, Gd v D (fx _ T.af O) x → R p Y T v D x O.toSubgroup (fx _ T.af O)
def OrdinaryDiscs : Prop := ForAllCoverLayers fun p _ _ T v D x _ L => (∀ V, IsPlaceTrivialOnConstants (Qb p) V → ∃ W, IsSpecialFibrePoint₂ p v W ∧ PlaceLiesInResidueDisc L x W V) ∧ ∀ W, IsSpecialFibrePoint₂ p v W → ∃ (A : Subring T.KK) (s : A) (φ : A →+* PowerSeries (Qb p)), (A : Set T.KK) = ModelLocalRing L x W ∧ IsParameterAt L W s ∧ φ s = PowerSeries.X ∧
  (∀ a : A, (∀ c, a.1 = algebraMap _ _ c → φ a = PowerSeries.C c) ∧ IsGreatest (Set.range fun n => ‖PowerSeries.coeff n (φ a)‖) (v a) ∧ FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (Set.range fun n => PowerSeries.coeff n (φ a))) ∧
    ∃ a' : A, a' * D s = D a ∧ φ a' = PowerSeries.derivative (R := _) (φ a)) ∧ (∀ c : Qb p, ‖c‖ < 1 → ∃ V, PlaceLiesInResidueDisc L x W V ∧ V.valuation (s - algebraMap _ _ c) < 1) ∧
  ∀ V (c : Qb p), PlaceLiesInResidueDisc L x W V → V.valuation (s - algebraMap _ _ c) < 1 → IsParameterAt L V (s - algebraMap _ _ c) ∧ ∀ a : A, ∃ b, HasSum (fun n => PowerSeries.coeff n (φ a) * c ^ n) b ∧ V.valuation (a - algebraMap _ _ b) < 1 ∧
    (a.1 - algebraMap _ _ b) / (s.1 - algebraMap _ _ c) ∈ A
section
variable {p : ℕ} [Fact p.Prime] {Y : Su p} (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (x : T.KK) (ζ : ℕ → Qb p) (W : ValuationSubring T.KK) (s : T.KK)
def OrdinaryDiscRegularFunctions : Set T.KK := {a | ∃ c : Qb p, c ≠ 0 ∧ IsIntegral (Subring.closure (ModelLocalRing (fx (Qb p) T.af ⊤) x W)) (c • a)}
def IsOrdinaryDiscPoint (z : T.KK → ℂ_[p]) : Prop := (∀ c : Qb p, z (algebraMap _ _ c) = c) ∧ (∀ a ∈ OrdinaryDiscRegularFunctions T x W, ∀ b ∈ OrdinaryDiscRegularFunctions T x W, z (a + b) = z a + z b ∧ z (a * b) = z a * z b) ∧ ∀ a ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x W, W.valuation a < 1 → ‖z a‖ < 1
structure IsUnbranchedDiscParameter : Prop where
  pt : IsSpecialFibrePoint₂ p v W
  pa : s ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x W ∧ IsParameterAt (fx (Qb p) T.af ⊤) W s
  ur : ∀ V d, PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W V → (∀ a, T.af d a ∈ V ↔ a ∈ V) → d = 1
def ty (z : T.KK → ℂ_[p]) (a : T.KK) (n : ℕ) : ℂ_[p] := z ((fun b => D b / D s)^[n] a) / n.factorial
variable {O : Subgroup Y.Q} (l : O →* Multiplicative ℤ_[p])
variable (O) in
def LiesOnSameSheet (z z' : T.KK → ℂ_[p]) : Prop := IsOrdinaryDiscPoint T x W z ∧ IsOrdinaryDiscPoint T x W z' ∧ ∀ a ∈ OrdinaryDiscRegularFunctions T x W, a ∈ fx (Qb p) T.af O → HasSum (fun n => ty T D s z a n * (z' s - z s) ^ n) (z' a)
def IsOrdinaryFormApproximation (a : T.KK) (r : ℝ) : Prop := a ∈ OrdinaryDiscRegularFunctions T x W ∧ a ∈ fx (Qb p) T.af O ∧ IsLeadApproximation T v D ζ l (a * D s) r
def IsOrdinarySimpleZero (z : T.KK → ℂ_[p]) : Prop := IsUnbranchedDiscParameter T v x W s ∧ IsOrdinaryDiscPoint T x W z ∧ (∀ a r, IsOrdinaryFormApproximation T v D x ζ W s l a r → ‖z a‖ ≤ r) ∧ ∃ δ > 0, ∃ r, ∀ a, 0 < r ∧ (IsOrdinaryFormApproximation T v D x ζ W s l a r → δ ≤ ‖z (D a / D s)‖)
def MovesPointTo (σ : RingAut T.KK) (z z' : T.KK → ℂ_[p]) : Prop := ∃ g : padicAbsGaloisGroup p, (∀ c, σ (algebraMap _ _ c) = algebraMap _ _ (g c)) ∧ ∀ a ∈ OrdinaryDiscRegularFunctions T x W, z' (σ a) = g • z a
def OrdinaryTowerAutomorphisms (N : Subfield T.KK) : Set (RingAut T.KK) := {τ | (∀ a ∈ N, τ a = a) ∧ (∀ q, Commute τ (T.af q)) ∧ ∀ a, v (τ a) = v a}
def OrdinaryAutomorphismCondition (σ : RingAut T.KK) : Prop := ∀ c : Qb p, ‖c‖ ≤ 1 → v (σ (algebraMap _ _ c) - algebraMap _ _ c) < 1
end
def AW (R : ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q), AbsoluteValue T.KK ℝ → Derivation (Qb p) T.KK T.KK → T.KK → (ℕ → Qb p) → Subgroup Y.Q → Prop) : Prop := ForAllCoversWithDerivation fun p _ Y T v D x => ∀ (ζ : ℕ → Qb p) (O : OpenSubgroup Y.Q),
  Gd v D (fx _ T.af ⊤) x → (∀ d a, v (T.af d a) = v a) → (∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) → R p Y T v D x ζ O.toSubgroup
def OrdinaryDiscPointsLemma : Prop := AW fun p _ _ T v D x _ O => ∀ W s, IsUnbranchedDiscParameter T v x W s → (∀ a ∈ OrdinaryDiscRegularFunctions T x W, D a / D s ∈ OrdinaryDiscRegularFunctions T x W) ∧ (∀ c : ℂ_[p], ‖c‖ < 1 → ∃ z, IsOrdinaryDiscPoint T x W z ∧ z s = c) ∧ (∀ a, a ∈ OrdinaryDiscRegularFunctions T x W ↔ ∀ V, PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W V → a ∈ V) ∧
  ∀ z, IsOrdinaryDiscPoint T x W z → (∀ a ∈ OrdinaryDiscRegularFunctions T x W, ‖z a‖ ≤ v a) ∧ (∀ d, (∀ a ∈ OrdinaryDiscRegularFunctions T x W, a ∈ fx (Qb p) T.af O → z (T.af d a) = z a) → d ∈ O) ∧ ∀ z', IsOrdinaryDiscPoint T x W z' → (z' s = z s → ∀ a ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x W, z' a = z a) ∧
    ((∀ a ∈ OrdinaryDiscRegularFunctions T x W, a ∈ fx (Qb p) T.af O → z' a = z a) → ∃ d ∈ O, ∀ a ∈ OrdinaryDiscRegularFunctions T x W, z' a = z (T.af d a))
def SheetsOfOneRadius : Prop := AW fun p _ _ T v D x _ O => ∀ W s, IsUnbranchedDiscParameter T v x W s → ∃ ρ > (0 : ℝ), ∀ z, IsOrdinaryDiscPoint T x W z → (∀ a ∈ OrdinaryDiscRegularFunctions T x W, a ∈ fx (Qb p) T.af O → ∀ n, ‖ty T D s z a n‖ * ρ ^ n ≤ v a) ∧
  ∀ c : ℂ_[p], ‖c‖ < ρ → ∃ z', LiesOnSameSheet T D x W s O z z' ∧ z' s = z s + c
def RemovalOfPoles : Prop := AW fun p _ _ T v D x ζ O => ∀ W s, IsUnbranchedDiscParameter T v x W s → ∃ ρ > (0 : ℝ), ∃ C : ℝ, ∀ (l : O →* Multiplicative ℤ_[p]) m y, Continuous l → Km T ζ l m y → ∃ a, IsOrdinaryFormApproximation T v D x ζ W s l a (C / p ^ m) ∧ v a ≤ C ∧ ∀ z, IsOrdinaryDiscPoint T x W z →
  ∃ g ∈ fx (Qb p) T.af O, ∀ f, f = (g * y) ^ p ^ m → f ∈ OrdinaryDiscRegularFunctions T x W ∧ z f ≠ 0 ∧ ∀ n, ‖PowerSeries.coeff n (PowerSeries.mk (ty T D s z (D f / D s)) * (PowerSeries.mk (ty T D s z f))⁻¹) - ty T D s z a n‖ * ρ ^ n ≤ C / p ^ m
def OrdinaryKummerRootsExist : Prop := AW fun p _ _ T v _ _ ζ O => ∀ m, (∀ l : O →* Multiplicative ℤ_[p], Continuous l → ∃ y, Km T ζ l m y) ∧ ∀ N, ∀ σ ∈ OrdinaryTowerAutomorphisms T v N, σ (algebraMap _ _ (ζ m)) = algebraMap _ _ (ζ m)
def OrdinaryDiscEquivariance : Prop := AW fun p _ _ T v D x ζ O => ∀ N W s (g : padicAbsGaloisGroup p), ∀ σ ∈ OrdinaryTowerAutomorphisms T v N, IsUnbranchedDiscParameter T v x W s → (∀ c, σ (algebraMap _ _ c) = algebraMap _ _ (g c)) → (∃ W', IsUnbranchedDiscParameter T v x W' (σ s) ∧ σ '' OrdinaryDiscRegularFunctions T x W = OrdinaryDiscRegularFunctions T x W' ∧ ∀ a, σ a ∈ W' ↔ a ∈ W) ∧
  ∀ W' s' z, IsUnbranchedDiscParameter T v x W' s' → σ '' OrdinaryDiscRegularFunctions T x W = OrdinaryDiscRegularFunctions T x W' → IsOrdinaryDiscPoint T x W z → (∃ z', IsOrdinaryDiscPoint T x W' z' ∧ MovesPointTo T x W σ z z') ∧ ∀ z', MovesPointTo T x W σ z z' → (∀ c : Qb p, z' (algebraMap _ _ c) = c) → IsOrdinaryDiscPoint T x W' z' ∧
    (∀ l : O →* Multiplicative ℤ_[p], Continuous l → IsOrdinarySimpleZero T v D x ζ W s l z → IsOrdinarySimpleZero T v D x ζ W' s' l z') ∧ ∀ u u', IsOrdinaryDiscPoint T x W u → MovesPointTo T x W σ u u' → ‖u' s' - z' s'‖ = ‖u s - z s‖ ∧ ∀ ρ : ℝ,
      (∀ a ∈ OrdinaryDiscRegularFunctions T x W, a ∈ fx (Qb p) T.af O → ∀ n, ‖ty T D s z a n‖ * ρ ^ n ≤ v a) → ‖u s - z s‖ < ρ → LiesOnSameSheet T D x W s O z u → LiesOnSameSheet T D x W' s' O z' u'
open Polynomial
section
variable {p : ℕ} [Fact p.Prime] {Y : Su p} (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (x : T.KK) (ζ : ℕ → Qb p) (τ : Y.Q →* Multiplicative ℤ_[p]) (W : ValuationSubring T.KK)
def OrdinaryFunctionCondition (m : T.KK) : Prop := v m = 1 ∧ ∃ y, y ^ p ∈ fx (Qb p) T.af ⊤ ∧ m = p * D y / y
def IsOrdinaryPointOver (z : T.KK → ℂ_[p]) : Prop := IsOrdinaryDiscPoint T x W z ∧ ∀ a ∈ OrdinaryDiscRegularFunctions T x W, (∀ d ∈ DistinguishedElements T v, T.af d a = a) → W.valuation a < 1 → ‖z a‖ < 1
def KeepsOrdinaryDiscAndPoints (σ : RingAut T.KK) : Prop := σ '' OrdinaryDiscRegularFunctions T x W = OrdinaryDiscRegularFunctions T x W ∧ ∀ z, IsOrdinaryPointOver T v x W z → ∃ z', IsOrdinaryPointOver T v x W z' ∧ MovesPointTo T x W σ z z'
def OrdinarySubgroupMapCondition (H : Subgroup Y.Q) (E : Y.Q → ℤ_[p]) : Prop := ContinuousOn E H ∧ ∀ a ∈ H, ∀ b ∈ H, E (a * b) = E a + E b
end
def C4 : Prop := AW fun p _ _ T v D x _ _ => ∀ N (B : Finset T.KK) (S : Finset (ValuationSubring T.KK)) (K₀ : IntermediateField ℚ_[p] (Qb p)), IsModelSubfield T N → IsOrdinaryFrame T v D x ⊤ → (∀ W ∈ S, ∃ s, IsUnbranchedDiscParameter T v x W s) → FiniteDimensional ℚ_[p] K₀ →
  ∃ K₁ ≥ K₀, ∃ e, ∀ n, ∃ (K : IntermediateField ℚ_[p] (Qb p)) (ϖ : _) (Z : Subgroup (RingAut T.KK)) (r : Z →* (Qb p ≃ₐ[K] Qb p)), LocalFieldPairCondition K₁ K e n ϖ ∧ GaloisSubgroupCondition K r.range ∧ ∀ σ : Z, σ.1 ∈ OrdinaryTowerAutomorphisms T v N ∧ OrdinaryAutomorphismCondition T v σ ∧ (∀ a ∈ B, σ.1 a = a) ∧
    (∀ W ∈ S, KeepsOrdinaryDiscAndPoints T v x W σ) ∧ ∀ c, σ.1 (algebraMap _ _ c) = algebraMap _ _ (r σ c)
def EveryClassIsNormBelow {p : ℕ} [Fact p.Prime] {Y : Su p} (P : OpenSubgroup Y.Q) : Prop := ∀ V ≤ P, ∀ (W : Subgroup V.toSubgroup) [W.FiniteIndex] (e : V.toSubgroup →* Multiplicative ℤ_[p]), IsOpen (W : Set V.toSubgroup) → Continuous e →
  ∃ l : W →* Multiplicative ℤ_[p], Continuous l ∧ MonoidHom.transfer l = e
end ProPGrothendieck.CurveTowers.A.P
