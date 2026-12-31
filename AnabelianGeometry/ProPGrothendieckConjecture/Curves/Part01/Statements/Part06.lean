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
open Polynomial
section
variable {p : ℕ} [Fact p.Prime] {Y : Su p} (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (x : T.KK) (ζ : ℕ → Qb p) (τ : Y.Q →* Multiplicative ℤ_[p]) (W : ValuationSubring T.KK)
def OrdinaryFunctionCondition (m : T.KK) : Prop := v m = 1 ∧ ∃ y, y ^ p ∈ fx (Qb p) T.af ⊤ ∧ m = p * D y / y
def OrdinarySubgroupMapCondition (H : Subgroup Y.Q) (E : Y.Q → ℤ_[p]) : Prop := ContinuousOn E H ∧ ∀ a ∈ H, ∀ b ∈ H, E (a * b) = E a + E b
end
def EveryClassIsNormBelow {p : ℕ} [Fact p.Prime] {Y : Su p} (P : OpenSubgroup Y.Q) : Prop := ∀ V ≤ P, ∀ (W : Subgroup V.toSubgroup) [W.FiniteIndex] (e : V.toSubgroup →* Multiplicative ℤ_[p]), IsOpen (W : Set V.toSubgroup) → Continuous e →
  ∃ l : W →* Multiplicative ℤ_[p], Continuous l ∧ MonoidHom.transfer l = e
end ProPGrothendieck.CurveTowers.A.P
