import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Main
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.GaussPoint

noncomputable section
namespace ProPGrothendieck.CurveTowers.F
open Filter IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] (v : AbsoluteValue F ℝ) (D : Derivation (Qb p) F F) (L : IntermediateField (Qb p) F)
def ResidueNotPthPower (s : F) : Prop := s ∈ L ∧ v s ≤ 1 ∧ ∀ b ∈ L, 1 ≤ v (s - b ^ p)
def IsSmoothWithCoordinate (s : F) : Prop := ResidueNotPthPower v L s ∧ (∀ A : Finset L, ∃ (N : Subfield F) (ϖ : Qb p), N ≤ L.toSubfield ∧ (∀ a ∈ A, a.1 ∈ N) ∧ algebraMap _ F ϖ ∈ N ∧ ∀ a ∈ N, (a ≠ 0 → ∃ n : ℤ, v a = ‖ϖ‖ ^ n) ∧
    (v a ≤ 1 → ∃ b : Fin p → N, v (a - ∑ i, s ^ i.1 * (b i).1 ^ p) < 1)) ∧ (∀ a, v a ≤ 1 → (∀ n, ∃ b ∈ L, v (a - b ^ p ^ n) < 1) → ∃ c, v (a - algebraMap (Qb p) F c) < 1) ∧ D s ≠ 0 ∧ ∀ a ∈ L, D a ∈ L ∧ v (D a) ≤ v a * v (D s)
def IsRadicialStep (ζ η : Qb p) (G y z : F) (σ : F ≃ₐ[L] F) : Prop := IsPrimitiveRoot ζ p ∧ ‖ζ - 1‖ < ‖η‖ ∧ ‖η‖ ≤ 1 ∧ IsSmoothWithCoordinate v D L G ∧ y ^ p = 1 + η ^ p • G ∧ y = 1 + η • z ∧ σ y = ζ • y
end
def ForAllDerivationFields (T : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (Qb p) F], AbsoluteValue F ℝ → Derivation (Qb p) F F → IntermediateField (Qb p) F → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (Qb p) F] (v : AbsoluteValue F ℝ) D L, p ≠ 2 → IsNonarchimedean v → (∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) → T p F v D L
def S0 : Prop := ForAllDerivationFields fun p _ F _ _ v D L => ∀ s, IsSmoothWithCoordinate v D L s → (∀ (b : Fin p → L) j, v (b j) ^ p ≤ v (∑ i, s ^ i.1 * (b i).1 ^ p)) ∧ ∀ a ∈ L, (∃ b : Fin p → L, v (a - ∑ i, s ^ i.1 * (b i).1 ^ p) ≤ v a * v (p : F)) ∧
  (v a ≤ 1 → (ResidueNotPthPower v L a ↔ v (D a) = v (D s))) ∧ (ResidueNotPthPower v L a → IsSmoothWithCoordinate v D L a)
def KummerNormalForm : Prop := ForAllDerivationFields fun p _ _ _ _ v D L => ∀ s (ζ : Qb p), IsSmoothWithCoordinate v D L s → IsPrimitiveRoot ζ p → ∀ f ∈ L, f ≠ 0 → ∃ g ∈ L, ∃ G ∈ L, ∃ η : Qb p, f = g ^ p * (1 + η ^ p • G) ∧ v G ≤ 1 ∧ (η = ζ - 1 ∨ ‖ζ - 1‖ < ‖η‖ ∧ ‖η‖ ≤ 1 ∧ ResidueNotPthPower v L G)
def ST : Prop := ForAllDerivationFields fun p _ F _ _ v D L => ∀ ζ η G y z σ L' δ, IsRadicialStep v D L ζ η G y z σ → L' = L⟮y⟯.restrictScalars (Qb p) → δ = v (p : F) / ‖η‖ ^ (p - 1) → IsSmoothWithCoordinate v D L' z ∧ v (z ^ p - G) ≤ δ ∧ v (D G) = δ * v (D z) ∧
  ∀ a ∈ L', (∃ b : Fin p → L, a = ∑ i, (b i).1 * z ^ i.1 ∧ ∀ i, v (b i) ≤ v a) ∧ v (σ a - a) * ‖η‖ ≤ ‖ζ - 1‖ * v a ∧ v (∑ i ∈ Finset.range p, (σ ^ i) a) ≤ δ * v a
def UnramifiedStepLemma : Prop := ForAllDerivationFields fun p _ F _ _ v D L => ∀ s (ζ : Qb p) G (y : F) (σ : F ≃ₐ[L] F), IsSmoothWithCoordinate v D L s → IsPrimitiveRoot ζ p → G ∈ L → v G ≤ 1 → y ^ p = 1 + (ζ - 1) ^ p • G → σ y = ζ • y → (∀ a, v (σ a) = v a) →
  IsSmoothWithCoordinate v D (L⟮y⟯.restrictScalars (Qb p)) s
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] (T : BranchedGaloisCover (Qb p) Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (ζ : ℕ → Qb p) (t : Q →* Q)
def Km {O : Subgroup Q} (e : O →* Multiplicative ℤ_[p]) (m : ℕ) (y : T.KK) : Prop := y ≠ 0 ∧ ∀ d : O, T.af d y = ζ m ^ (e d).toAdd.appr m • y
def IsLeadApproximation {O : Subgroup Q} (e : O →* Multiplicative ℤ_[p]) (ξ : T.KK) (r : ℝ) : Prop := Continuous e ∧ ∀ᶠ m in atTop, ∀ y, Km T ζ e m y → v (p ^ m * D y / y - ξ) < r
end
end ProPGrothendieck.CurveTowers.F
