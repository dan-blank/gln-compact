import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.CurveTowers.T
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements IsModelSubfield)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup EveryKillingClassIsNorm)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {Y : Su p} {γ r : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q) (t : Y.Q →* Y.Q) (B : Subgroup Y.Q) (J : Finset Y.Q)
def CuspIsIndexedIn (i : Fin (r + 1)) (q : Y.Q) : Prop := i = 0 ∧ ∃ z ∈ J, ∃ u ∈ B, ∃ a, q = u * z * S.c 0 a
def CuspidalDiscAuxiliaryCondition : Prop := ∀ z ∈ J, ∀ z' ∈ J, CuspIsIndexedIn S B {z} 0 z' → z' = z
def nb : ℕ := Nat.card (DoubleCoset.Quotient (B : Set Y.Q) (Set.range (S.c 0)))
def Kf (a : ℕ) : Subgroup Y.Q := (Subgroup.closure {d ∈ B | ∃ i q x, ¬ CuspIsIndexedIn S B J i q ∧ d = (q * S.c i x * q⁻¹) ^ if i = 0 then 1 else p ^ a}).topologicalClosure
def Ba : Prop := t.range ≤ B ∧ ∀ (i : Fin r) q, cu S i.succ q ∈ B
variable {B} (e s : B →* Multiplicative ℤ_[p])
def HasUnitResiduesAt : Prop := ClassKillsSubgroup (Kf S B J 0) e ∧ ∀ z ∈ J, ∃ (d : B) (x : _), d = z * S.c 0 x * z⁻¹ ∧ IsUnit (e d).toAdd
def NormCongruentModulo {O : Subgroup Y.Q} (l : O →* Multiplicative ℤ_[p]) (c : ℤ_[p]) : Prop := ∃ (h : O ≤ B) (_ : (O.subgroupOf B).FiniteIndex), ∀ d, c ∣ ((l.comp (Subgroup.subgroupOfEquivOfLe h).toMonoidHom).transfer d).toAdd - (e d).toAdd
variable (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (ζ : ℕ → Qb p) (W : CurveTowers.T.L.ResidueDisc₂ T.KK) (x : T.KK) (C : ℕ) (σ : ℝ)
def HasClassOfRelativeSize (ρ : ℝ) : Prop := CuspidalDiscAuxiliaryCondition S B J ∧ HasUnitResiduesAt S J e ∧ ClassKillsSubgroup t.range e ∧ ∃ y ξ, Km T ζ e 1 y ∧ v y = 1 ∧ v (y ^ p - 1) ≤ ρ ∧ ξ = p * D y / y ∧ IsLeadApproximation T v D ζ e ξ (v ξ) ∧ v ξ = ρ * σ ∧ HasPowerOrderAt T v D (fx _ T.af ⊤) W x ξ C (nb S B - p ^ C - J.card)
variable (B) in
def IsRootOfCoordinate (x' : T.KK) : Prop := B.index = p ^ C ∧ x' ∈ fx (Qb p) T.af B ∧ v (x' ^ p ^ C - x) < 1
def IsBaseWithClosedClass (τ : (⊤ : Subgroup Y.Q) →* Multiplicative ℤ_[p]) : Prop := Ba S t B ∧ NormCongruentModulo τ s p ∧ HasClassOfRelativeSize S t ∅ s T v D ζ W x C σ 1 ∧ ∃ x', IsRootOfCoordinate B T v x C x' ∧ v (D x') = σ ∧ HasPowerOrderAt T v D (fx _ T.af ⊤) W x (D x') C (nb S B - p ^ C)
end
def ForAllSurfaceGroupSubgroups (R : ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (γ r : ℕ), CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q → (Y.Q →* Y.Q) → Subgroup Y.Q → Prop) : Prop := ForAllSurfaceGroupEndomorphisms fun p _ Y γ r S t => ∀ B : OpenSubgroup Y.Q, R p Y γ r S t B.toSubgroup
def FreeLayersOverBase : Prop := ForAllSurfaceGroupSubgroups fun p _ Y γ r S t B => ∀ J a K, Ba S t B → J.Nonempty → CuspidalDiscAuxiliaryCondition S B J → K = Kf S B J a → EveryKillingClassIsNorm p K B ∧ ∃ O : OpenSubgroup Y.Q, K ⊔ t.range ≤ O ∧ O.toSubgroup ≤ B ∧ ∀ H ≤ O, (K ⊔ t.range ≤ H → Fr (K ⊔ t.range) H ⊤) ∧
  ∀ (l : Lw Y) (I : Subgroup Y.Q), l.U = B → l.K = K → l.a = a → l.Nn + p ^ a * (B.index + nb S B) + B.index * r = p ^ a * (B.index * (2 * γ + r) + J.card) → K ≤ H → Function.Surjective l.τ → IsClosed (I : Set Y.Q) → (∀ b, SubgroupPairCondition₂ I (H ⊓ CurveTowers.T.B.CharacterLevelSubgroup₂ l.τ b) ⊤) → ∃ P : FreeLayerCuspidal S l, P.O = H ∧ P.HasRamifiedCuspidalLayers (I ∩ l.U)
def FT : Prop := K.AV fun p _ _ T v D ζ U s => ∀ (e : U →* _) y ξ, Km T ζ e 1 y → v y = 1 → ξ = p * D y / y → v (y ^ p - 1) * v (D s) ≤ v ξ → ‖ζ 1 - 1‖ ^ p * v (D s) < v ξ → (CurveTowers.T.B.CharacterLevelSubgroup₂ e 1).relIndex U = p ∧ SubgroupPairCondition₂ (DistinguishedElements T v) (CurveTowers.T.B.CharacterLevelSubgroup₂ e 1) U ∧ ∀ a ∈ fx (Qb p) T.af U, v a ≤ 1 →
  (∃ a' ∈ fx (Qb p) T.af (CurveTowers.T.B.CharacterLevelSubgroup₂ e 1), v (a' ^ p - a) < 1) ∧ ∀ a' ∈ fx (Qb p) T.af (CurveTowers.T.B.CharacterLevelSubgroup₂ e 1), v (a' ^ p - a) < 1 → v ((p * D a') ^ p - ξ ^ (p - 1) * D a) < v ξ ^ (p - 1) * v (D s)
def NormFormsOnRadicialLayer : Prop := K.AV fun p _ Y T v D ζ U s => ∀ (O : OpenSubgroup Y.Q) C s' (e : U →* _) (l : O.toSubgroup →* _) ξ, O.toSubgroup ≤ U → SubgroupPairCondition₂ (DistinguishedElements T v) O U → O.toSubgroup.relIndex U = p ^ C → s' ∈ fx (Qb p) T.af O → v (s' ^ p ^ C - s) < 1 → IsSmoothWithCoordinate v D (fx _ T.af O) s' ∧
  (∀ a ∈ fx (Qb p) T.af U, ∀ a' ∈ fx (Qb p) T.af O, v a ≤ 1 → v (a' ^ p ^ C - a) < 1 → v ((D a' / D s') ^ p ^ C - D a / D s) < 1) ∧
  (Continuous l → NormCongruentModulo e l p → IsLeadApproximation T v D ζ e (ξ * D s) (v (D s)) → ∃ μ ∈ fx (Qb p) T.af O, IsLeadApproximation T v D ζ l (μ * D s') (v (D s')) ∧ v (μ ^ p ^ C - ξ) < 1)
def ForAllBasesWithClass (R : ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) (T : BranchedGaloisCover (Qb p) Y.Q), AbsoluteValue T.KK ℝ → Derivation (Qb p) T.KK T.KK → (ℕ → Qb p) → ∀ γ r, CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q → (Y.Q →* Y.Q) → CurveTowers.T.L.ResidueDisc₂ T.KK → T.KK → ((⊤ : Subgroup Y.Q) →* Multiplicative ℤ_[p]) → Prop) : Prop :=
  ForAllRetractedTowers fun p _ Y T v D x ζ γ r S V t => ∀ W s τ, CurveTowers.T.L.IsDiscParameter₂ v D (fx _ T.af ⊤) W s → (∀ V', CurveTowers.T.L.PlaceLiesInLocalDisc p W V' ↔ PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W.W V') → CurveTowers.T.L.PlaceLiesInLocalDisc p W (V 0) → IsBaseWithClosedClass S t τ T v D ζ W s 0 1 τ → R p Y T v D ζ γ r S t W s τ
def ClustersLemma : Prop := ForAllBasesWithClass fun p _ Y T v D ζ _ _ S t W x τ => ∀ (B : OpenSubgroup Y.Q) (s : B.toSubgroup →* _) C σ j, ∀ a ≠ 0, IsBaseWithClosedClass S t s T v D ζ W x C σ τ → 2 ≤ j → j ≤ p →
  ∃ (J : _) (e : CurveTowers.T.B.CharacterLevelSubgroup₂ s a →* _), J.card = j ∧ HasClassOfRelativeSize S t J e T v D ζ W x (C + a) (p ^ a * σ) (‖ζ a - 1‖ ^ (j - 1))
end ProPGrothendieck.CurveTowers.W
