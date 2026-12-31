import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part06
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter IntermediateField ProPGrothendieck.CurveTowers.F Multiplicative
open ProPGrothendieck.CurveTowers.C (c2_tr c2_ad val_mul_sub_mul_le c2_le c2_fr c2S exists_val_eq_norm_of_mem val_pow_card_sub_prod_le)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {Y : ProPGrothendieck.CurveTowers.A.P.Su p} (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (x : T.KK) (ζ : ℕ → Qb p) (τ : Y.Q →* Multiplicative ℤ_[p]) (T₀ : Y.Q) (m : T.KK) (u : ℕ → T.KK) (U : Subgroup Y.Q)
structure c2H : Prop where
  hv : IsNonarchimedean v
  hc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖
  hz : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m
  iv : ∀ d a, v (T.af d a) = v a
  sm : IsSmoothWithCoordinate v D (fx _ T.af ⊤) x
  dx : D x = 1
  lg : OrdinaryFunctionCondition T v D m
  ld : IsLeadApproximation T v D ζ (τ.comp (⊤ : Subgroup _).subtype) m 1
  t1 : τ T₀ = ofAdd 1
  hu : ∀ k, Km T ζ (τ.comp (⊤ : Subgroup _).subtype) k (u k) ∧ v (u k) = 1
  uo : IsOpen (U : Set Y.Q)
  ut : T₀ ∈ U
  us : IsSmoothWithCoordinate v D (fx _ T.af U) x
variable {T v D x ζ τ T₀ m u U}
variable (H : c2H T v D x ζ τ T₀ m u U)
include H
end
end ProPGrothendieck.CurveTowers.A.P
