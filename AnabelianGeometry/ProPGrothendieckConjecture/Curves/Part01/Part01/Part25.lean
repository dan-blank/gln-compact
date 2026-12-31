import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part05
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFields.ValueGroup
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part08

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open ProPGrothendieck.CurveTowers.S (p0_int)
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK}
variable (T v D x) in
structure p0A : Prop where
  auxiliaryFullCondition : CentralizerFixesRootsOfUnity T
  na : IsNonarchimedean v
  vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖
  xm : x ∈ fx (Qb p) T.af ⊤
  dx : D x = 1
  iso : ∀ d a, v (T.af d a) = v a
  oy : ∀ O : OpenSubgroup Y.Q, DistinguishedElements T v ⊆ O → Gd v D (fx (Qb p) T.af O) x ∧ IsFunctionFieldOfGenus (Qb p) (fx (Qb p) T.af O) 1
  oz : IsOrdinaryFrame T v D x ⊤
variable (T v D x) in
structure p0B (X : CurveTowers.S.CharPTower p) (A : Subring T.KK) (r : A →+* X.E) (ρ : Y.Q →* X.F) : Prop extends p0A T v D x where
  mem : ∀ a, a ∈ A ↔ v a ≤ 1 ∧ ∀ d ∈ DistinguishedElements T v, T.af d a = a
  ker : ∀ a, r a = 0 ↔ v a < 1
  c : Continuous ρ
  s : Function.Surjective ρ
  k : (ρ.ker : Set Y.Q) = DistinguishedElements T v
  eqv : ∀ d (a a' : A), a' = T.af d a → r a' = ρ d • r a
  con : ∀ b, (∃ c, b = algebraMap X.k _ c) ↔ ∃ (a : A) (c : Qb p), a.1 = algebraMap _ _ c ∧ r a = b
  rs : Function.Surjective r
  act : ∀ d, ∀ a ∈ A, T.af d a ∈ A
  der : ∀ a a' : A, D a = a' → X.d (r a) = r a'
  xx : ∀ a : A, a = x → r a = X.x

variable (T) in
def p0S (a : T.KK) : OpenSubgroup Y.Q := ⟨(MulAction.stabilizer _ a).comap T.af, T.lin.2 a⟩

variable {X : CurveTowers.S.CharPTower p} {A : Subring T.KK} {r : A →+* X.E} {ρ : Y.Q →* X.F} (h : p0B T v D x X A r ρ)
theorem p0_orb (J V : Subgroup Y.Q) {z : T.KK} (m : z ∈ fx (Qb p) T.af V) (g : J) (q : J ⧸ V.subgroupOf J) : T.af (g • q).out z = T.af g (T.af q.out z) := by
  obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul (V.subgroupOf J) (g • q.out)
  rw [← MulAction.Quotient.coe_smul_out, e, smul_eq_mul, Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul, RingAut.mul_apply, RingAut.mul_apply, (tower_mem_fixedField_iff T V z).1 m u.1.1 u.2]

theorem p0_fin (J : Subgroup Y.Q) (c : IsClosed (J : Set Y.Q)) (V : OpenSubgroup Y.Q) : Finite (J ⧸ V.toSubgroup.subgroupOf J) :=
  have : CompactSpace J := isCompact_iff_compactSpace.1 c.isCompact
  Subgroup.quotient_finite_of_isOpen _ (V.isOpen.preimage continuous_subtype_val)

include h
omit h in
theorem mem_iff_mem_of_pow_sub_lt_one {W' : ValuationSubring T.KK} (P : IsSpecialFibrePoint₂ p v W') {a b : T.KK} {n : ℕ} (n0 : n ≠ 0) (l : v (a ^ n - b) < 1) : a ∈ W' ↔ b ∈ W' := by
  rw [← W'.valuation_le_one_iff, ← pow_le_one_iff n0, ← map_pow, W'.valuation_le_one_iff]
  exact ⟨fun m => by simpa using sub_mem m (P.2.1 _ l), fun m => by simpa using add_mem (P.2.1 _ l) m⟩

variable {W : ValuationSubring X.E} {W' : ValuationSubring T.KK} (P : IsSpecialFibrePoint₂ p v W') (e : ∀ a : A, a.1 ∈ W' ↔ r a ∈ W)
include P e
end ProPGrothendieck.CurveTowers.A.P
