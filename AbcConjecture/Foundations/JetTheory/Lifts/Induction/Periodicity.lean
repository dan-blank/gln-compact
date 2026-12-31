module

public import AbcConjecture.Foundations.JetTheory.Lifts.Induction.BaseCase
public import AbcConjecture.Foundations.JetTheory.Lifts.RationalCurve

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Chain
open HCone

variable {A : Arith} {d : Degree A} {C : ℝ} {n C₀ : ℕ} (hA : HeightLaws d C) (h₀ : 10 ≤ C₀)

theorem seed_mono {s : Sc} {𝒮 : Fam A n C₀ s} {j : ℕ} {B : BoxAtLevel s n C₀ j} {G : A.M.F} {ε ε' D : ℝ}
    (h : Seed d 𝒮 B G ε D) (hε : ε ≤ ε') : Seed d 𝒮 B G ε' D := ⟨h.rat, h.lift.mono hε hε, h.off⟩
theorem state_mono {s : Sc} (hs : Large s) {𝒮 : Fam A n C₀ s} {j : ℕ} {B : BoxAtLevel s n C₀ j} {y : A.M.F}
    {R R' D D' ε ε' : ℝ} (h : State d 𝒮 B y R D ε) (hR : R ≤ R') (hD : D ≤ D') (hε : ε ≤ ε') :
    State d 𝒮 B y R' D' ε' :=
  have hl := mul_le_mul_of_nonneg_right hε hs.lam_pos.le
  ⟨h.rat.mono hR hD, h.nearK, h.shadow.mono hε fun _ ⟨yo, sh, range, near⟩ =>
    ⟨yo, sh.mono hl, range.mono hR, near.trans hl⟩⟩

theorem per_prime {s : Sc} {p : Nat.Primes} (S : Site (p := p) (A.res p) n s.lam s.eta) {q q' : ℕ} [NeZero q]
    [NeZero q'] (hq : 2 ≤ q) (hq' : 2 ≤ q') (B : Box q q') {j : ℕ} (hj : j ≤ n) {y G : (A.res p).M.F}
    {yo : (NameSampleSpace → ZMod q) → S.W.M.F} (eqv : Eqv yo) {δ ε e : ℝ} (near : dist y (S.inc (yo B.X)) ≤ δ)
    (lift : ∀ E, Hat s E (iv B.Y) → dist G (S.inc (S.T.G j E)) ≤ ε)
    (move : dist (B.g p • (y ⊞₂ hiN s.eta s.lam • G)) (y ⊞₂ hiN s.eta s.lam • G) ≤ e) :
    Per S.T s j (e + 2 * δ + 2 * (hiN s.eta s.lam * ε)) q' yo := by
  set ϱ := hiN s.eta s.lam
  have hX := unif_name hq B.lX
  have hY := local_intValue (unif_name hq' B.lY).1
  have close : ∀ E, Hat s E (iv B.Y) → dist (y ⊞₂ ϱ • G) (S.inc (yo B.X ⊞₂ ϱ • S.T.G j E)) ≤ δ + ϱ * ε := by
    intro E hE
    rw [S.inc_box, S.inc_smul]
    refine (dist_box _ _ _ _).trans (add_le_add near ?_)
    rw [HCone.dist_smul]
    exact mul_le_mul_of_nonneg_left (lift E hE) ϱ.2
  have box : ∀ E, Hat s E (iv B.Y) → dist (yo (variableMap₂ (B.g p) B.X) ⊞₂ ϱ • S.T.G j E) (yo B.X ⊞₂ ϱ • S.T.G j E) ≤
      e + 2 * δ + 2 * (ϱ * ε) := by
    intro E hE
    have hE' : Hat s (variableMap₂ (B.g p)⁻¹ E) (iv B.Y) := by
      have := hE.variableMap₆ hY (B.g p)⁻¹
      rwa [show variableMap₂ (B.g p)⁻¹ (iv B.Y) = iv B.Y from
        congrArg iv ((congrArg (variableMap₂ (B.g p)⁻¹) (B.shiftCoordSnd p).symm).trans (varMove_inv_cancel_left _ _))] at this
    have moved : yo (variableMap₂ (B.g p) B.X) ⊞₂ ϱ • S.T.G j E = B.g p • (yo B.X ⊞₂ ϱ • S.T.G j (variableMap₂ (B.g p)⁻¹ E)) := by
      rw [g_box, smul_comm, eqv _ _ hX, (S.T.GIsNormalPoint j hj).eqv _ _ hE'.1, varMove_cancel_inv]
    have h₁ := close _ hE'
    rw [← dist_smul (B.g p), dist_comm] at h₁
    rw [moved, ← S.inc_dist, S.inc_act]
    linarith [close E hE, dist_triangle4 (B.g p • S.inc (yo B.X ⊞₂ ϱ • S.T.G j (variableMap₂ (B.g p)⁻¹ E)))
      (B.g p • (y ⊞₂ ϱ • G)) (y ⊞₂ ϱ • G) (S.inc (yo B.X ⊞₂ ϱ • S.T.G j E))]
  intro X Y E hXY hE
  obtain ⟨g, hg⟩ := conj' (B.unif hq hq').1 hXY.1 fun c => ((B.unif hq hq').2 c).trans (hXY.2 c).symm
  obtain rfl : X = variableMap₂ g B.X := funext fun ω => (congrArg Prod.fst (congrFun hg ω)).symm
  obtain rfl : Y = variableMap₂ g B.Y := funext fun ω => (congrArg Prod.snd (congrFun hg ω)).symm
  have hE' : Hat s (variableMap₂ g⁻¹ E) (iv B.Y) := varMove_inv_cancel_left g (iv B.Y) ▸ hE.variableMap₆ (hY.variableMap₅ g) g⁻¹
  have shift : (sh (variableMap₂ g B.X) fun ω => (p : ℕ) * iv (variableMap₂ g B.Y) ω) = variableMap₂ g (variableMap₂ (B.g p) B.X) := by
    rw [B.gX]
    rfl
  have := box _ hE'
  rwa [← dist_smul g, g_box, g_box, smul_comm, eqv _ _ hX, eqv _ _ (hX.variableMap₃ _), (S.T.GIsNormalPoint j hj).eqv _ _ hE'.1,
    varMove_cancel_inv, ← shift] at this

include h₀
include hA
end AbcFoundations.JetTheory.Chain
