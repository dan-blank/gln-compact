import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part02
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part01

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.B
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.R AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements IsModelSubfield OrdinarySubgroupMapCondition cu Kv CentralizerFixesRootsOfUnity ClassesWithTwoPoles)
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂ LocalGaloisTower)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup Kx)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {Y : Su p} (T : BranchedGaloisCover (Qb p) Y.Q) {r : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Y.Q)
def CuspRelationOverLayer (U : Subgroup Y.Q) (y z : Fin (r + 1) × Y.Q) : Prop := y.1 = z.1 ∧ y.2 * z.2⁻¹ ∈ U
def CharacterLevelSubgroup₂ {U : Subgroup Y.Q} (τ : U →* Multiplicative ℤ_[p]) (k : ℕ) : Subgroup Y.Q := ((Ideal.span {(p : ℤ_[p]) ^ k}).toAddSubgroup.toSubgroup.comap τ).map U.subtype
structure Lw where
  U : OpenSubgroup Y.Q
  (τ s : U.toSubgroup →* Multiplicative ℤ_[p])
  (ν a k : ℕ)
  x : Fin (ν + 2) → U.toSubgroup
  G : Fin (ν + 1) → Fin (r + 1) × Y.Q
  𝓜 : Finset (Fin ν)
  cl : Continuous τ ∧ Continuous s ∧ τ (x 0) = ofAdd 1 ∧ τ (x 1) = 1 ∧ s (x 0) = 1 ∧ s (x 1) = ofAdd 1 ∧ ∀ i q, ∃ d : U.toSubgroup, d = cu S i q ∧ τ d = 1 ∧ s d = 1
  cs : (∀ m : Fin ν, x m.succ.succ = cu S (G m.succ).1 (G m.succ).2) ∧ (∀ y, ∃! m, CuspRelationOverLayer U.toSubgroup y (G m)) ∧ 𝓜.Nonempty ∧ a ≠ 0 ∧ k ≠ 0
variable {S} (l : Lw S)
def Lw.CuspPowerSubgroup (e a : ℕ) : Subgroup Y.Q := Kx l.x (Fin.cons 0 (Fin.cons e fun m => if m ∈ l.𝓜 then p ^ a else 1))
abbrev Lw.K := l.CuspPowerSubgroup 0 l.a
abbrev Lw.N := l.CuspPowerSubgroup (p ^ l.k) l.a
def Lw.GenusOneAuxiliaryNumber : ℕ := p ^ l.a + (p ^ l.a - 1) * l.𝓜.card
def Lw.Cv (𝓨 : Finset (Fin (r + 1) × Y.Q)) : Prop := ∀ y ∈ 𝓨, CuspRelationOverLayer l.U.toSubgroup y (l.G 0) ∨ ∃ m ∈ l.𝓜, CuspRelationOverLayer l.U.toSubgroup y (l.G m.succ)
def Lw.GenusOneLayerCondition (H : OpenSubgroup Y.Q) : Prop := l.N ≤ H ∧ (l.x 1).1 ∈ H ∧ H ≤ l.U
def IsClassKillingSubgroup (K H : Subgroup Y.Q) (E : Y.Q → ℤ_[p]) : Prop := K ≤ H ∧ OrdinarySubgroupMapCondition H E ∧ ∀ d ∈ K, E d = 0
structure FreeLayerGenusOne where
  O : OpenSubgroup Y.Q
  P : Type
  [p1 : Group P] [p2 : TopologicalSpace P] [p3 : IsTopologicalGroup P] [p4 : CompactSpace P] [p5 : TotallyDisconnectedSpace P]
  n : ℕ
  z : Fin (n + 2) → P
  q : O.toSubgroup →* P
  fe : A.IsFreeProPOn₂ p z ∧ Continuous q ∧ Function.Surjective q ∧ q.ker.map O.toSubgroup.subtype = l.K ∧ l.GenusOneLayerCondition O
  ge : ¬ commutator P ≤ (Subgroup.closure (q '' {d | ∃ i o t, d.1 = o * S.c i t * o⁻¹})).topologicalClosure
  rk : ∀ W : OpenSubgroup P, (∃ (k : ℕ) (y : Fin (k + 2) → W.toSubgroup), A.IsFreeProPOn₂ p y ∧ k ≠ 0 ∧ (k + 1) * p ^ l.a = l.GenusOneAuxiliaryNumber * (O.toSubgroup.relIndex l.U.toSubgroup * W.toSubgroup.index)) ∧
    ∀ (d : O.toSubgroup) (w : W.toSubgroup) i o t, d.1 = o * S.c i t * o⁻¹ → w = q d → w ≠ 1 → ∃ e : W.toSubgroup →* Multiplicative ℤ_[p], Continuous e ∧ e w ≠ 1
attribute [instance] FreeLayerGenusOne.p1 FreeLayerGenusOne.p2 FreeLayerGenusOne.p3 FreeLayerGenusOne.p4 FreeLayerGenusOne.p5
variable {l} in
def FreeLayerGenusOne.up (P : FreeLayerGenusOne l) (W : Subgroup P.P) : Subgroup Y.Q := (W.comap P.q).map P.O.toSubgroup.subtype
variable (N : Subfield T.KK) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (ζ ϱ : ℕ → Qb p) (X : T.KK)
def GenusOneDiscCondition (n : ℕ) : Prop := ∃ (W : ResidueDisc₂ T.KK) (c : Qb p) (g : ℕ) (x : ℤ), IsDiscParameter₂ v D (fx _ T.af l.U) W (X - 1) ∧ IsUnbranchedOverDisc T l.K l.U W ∧ n.Coprime g ∧ g ≠ 0 ∧ IsCoprime x n ∧ ‖c‖ ^ (n * g) = (p : ℝ) ^ x ∧
  ∀ σ ∈ InertialCentralizer T N ∅, σ (c • X) = c • X ∧ (∀ a ∈ fx (Qb p) T.af l.U, v (σ a) = v a) ∧ (σ X = X → σ '' W.A = W.A)
variable {l} in
def NontrivialAtCuspsWithTails₂ (P : FreeLayerGenusOne l) (O : Subgroup P.P) (ψ : O →* ℂ_[p]) : Prop := (∀ i o, (∀ (d : P.O.toSubgroup) t, d.1 = o * S.c i t * o⁻¹ → P.q d = 1) ∨ ∃ (d : P.O.toSubgroup) (w : O) (t : _), d.1 = o * S.c i t * o⁻¹ ∧ w = P.q d ∧ ψ w ≠ 1) ∧
  ∃ (d : P.O.toSubgroup) (w : O) (m k : ℕ) (y : Fin (k + 2) → O), w = P.q d ∧ IsPrimitiveRoot (ψ w) (p ^ (m + 1)) ∧ ψ ^ p ^ (m + 1) = 1 ∧ A.IsFreeProPOn₂ p y ∧ M.HasConjugateTails (InertialCentralizer T N ∅) (fx (Qb p) T.af (P.up (ψ.ker.map O.subtype))) (T.af d) m (k + 1)
structure Lc (K I : Subgroup Y.Q) where
  Y' : L.Su p
  T' : LocalGaloisTower (Qb p) Y'.Q
  π : I →* Y'.Q
  ι : T'.KK →ₐ[Qb p] T.KK
  v' : AbsoluteValue T'.KK ℝ
  D' : Derivation (Qb p) T'.KK T'.KK
  Γ : Subgroup (RingAut T'.KK)
  ok : Continuous π ∧ Function.Surjective π ∧ ι.fieldRange = fx (Qb p) T.af K ∧ (∀ a, (∀ d, ι (T'.af (π d) a) = T.af d (ι a)) ∧ v' a = v (ι a) ∧ ι (D' a) = D (ι a)) ∧ ∀ γ, γ ∈ Γ ↔ ∃ σ ∈ InertialCentralizer T N ∅, ∀ a, ι (γ a) = σ (ι a)
end
def ForAllTowersWithSubgroup (R : ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q) (r : ℕ) (S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Y.Q), Lw S → Subfield T.KK → AbsoluteValue T.KK ℝ → Derivation (Qb p) T.KK T.KK → (ℕ → Qb p) → T.KK → Subgroup Y.Q → Prop) : Prop :=
  K.AV fun p _ Y T v D ζ U X => ∀ r S (l : Lw S) N (I : Subgroup Y.Q), U = l.U → IsModelSubfield T N → CentralizerFixesRootsOfUnity T → I = DistinguishedElements T v ∩ U → D X = 1 → R p Y T r S l N v D ζ X I
def GenusOneLocalTowerLemma : Prop := ForAllTowersWithSubgroup fun p _ Y T _ _ l N v D ζ _ I => (∀ f : ℕ → ℕ, ∃ c : Lc T N v D l.K I, ∀ O, c.Y'.nn O = max 2 (f O.index)) ∧ ∀ c : Lc T N v D l.K I, (∀ d, d ∈ L.LocalGroupSubset c.T' c.v') ∧ (fx (Qb p) c.T'.af ⊤).map c.ι = fx _ T.af (I ⊔ l.K) ∧
  ∀ (H : OpenSubgroup Y.Q) (e : H.toSubgroup →* Multiplicative ℤ_[p]) (O : Subgroup c.Y'.Q), H ≤ l.U → ClassKillsSubgroup l.K e → O = (H.toSubgroup.subgroupOf I).map c.π → IsOpen (O : Set c.Y'.Q) ∧ O.index = H.toSubgroup.relIndex I ∧
    ∃ e' : O →* Multiplicative ℤ_[p], Continuous e' ∧ (∀ (d : I) (d' : O) (h : H.toSubgroup), d' = c.π d → h.1 = d → e' d' = e h) ∧ (∀ m y, Km T ζ e m y → ∃ y', c.ι y' = y ∧ L.Km c.T' ζ e' m y') ∧
      ∀ ξ ρ, IsLeadApproximation T v D ζ e ξ ρ → ∃ ξ', v (c.ι ξ' - ξ) < ρ ∧ L.IsLocalLeadApproximation c.T' c.v' c.D' ζ e' ξ' ρ
def B1 : Prop := ForAllTowersWithSubgroup fun p _ _ T _ _ l N v D _ X I => ∀ (c : Lc T N v D l.K I) X' n, c.ι X' = X → GenusOneDiscCondition T l N v D X n → (∀ (g : ℕ) (x : ℤ) (b : Qb p), n.Coprime g → g ≠ 0 → IsCoprime x n → ‖b‖ ^ (n * g) = (p : ℝ) ^ x →
  ∃ Φ ∈ InertialCentralizerPResidual T N ∅, ∃ b' ω, Φ (algebraMap _ _ b) = algebraMap _ _ b' ∧ IsPrimitiveRoot ω n ∧ ‖b' / b - ω‖ < 1) → ¬ p ∣ n → IsSmoothWithCoordinate c.v' c.D' (fx _ c.T'.af ⊤) X' ∧ ∃ W : Qb p → ResidueDisc₂ c.T'.KK, L.CircleFieldAndGroup c.T' c.v' c.Γ (W '' {ω | ω ^ n = 1}) ∧
    ∀ ω, ω ^ n = 1 → L.IsUnbranchedDiscParameter₂ c.T' c.v' c.D' (W ω) (X' - algebraMap _ _ ω) ∧ ∀ ω', ω' ^ n = 1 → ∃ Φ ∈ L.LocalTowerAutomorphisms c.T' c.v' c.Γ, Φ '' L.LocalDiscRegularFunctions c.T' (W ω) = L.LocalDiscRegularFunctions c.T' (W ω') ∧ ∃ g : padicAbsGaloisGroup p, ∀ b, Φ (algebraMap _ _ b) = algebraMap _ _ (g b)
def B3 : Prop := ForAllTowersWithSubgroup fun p _ Y T _ _ l N v D ζ X I => ∀ (c : Lc T N v D l.K I) X' (P : FreeLayerGenusOne l) (O : OpenSubgroup P.P) (O' : Subgroup c.Y'.Q) (𝓛 : Set (O' →* Multiplicative ℤ_[p])), c.ι X' = X → IsSmoothWithCoordinate c.v' c.D' (fx _ c.T'.af ⊤) X' →
  O' = ((P.up O.toSubgroup).subgroupOf I).map c.π → c.Y'.nn O' * p ^ l.a = l.GenusOneAuxiliaryNumber * (P.up O.toSubgroup).relIndex l.U.toSubgroup → (∀ e, e ∈ 𝓛 ↔ ∃ E : Y.Q → ℤ_[p], IsClassKillingSubgroup l.K (P.up O.toSubgroup) E ∧ ∀ (d : I) (d' : O'), d' = c.π d → (e d').toAdd = E d) →
  ∀ e ∈ 𝓛, (L.HasLocalZeroOrbit c.T' c.v' c.D' ζ e c.Γ (Qb p)⟮X'⟯ fun a b => ∃ e ∈ 𝓛, e a ≠ e b) → ContainsCharacterBall p (NontrivialAtCuspsWithTails₂ T N P O.toSubgroup)
end ProPGrothendieck.CurveTowers.T.B
