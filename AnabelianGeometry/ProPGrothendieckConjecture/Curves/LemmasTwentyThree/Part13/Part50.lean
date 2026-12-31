import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part49
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part30

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements Kv CentralizerFixesRootsOfUnity p0S p0_orb p0_fin mem_iff_mem_of_pow_sub_lt_one specializes_mono_field p0_mv p0_cg place_lies_in_unique_disc place_smul_of_place exists_act_eq_primitiveRoot_pow_smul exists_conj_valuationSubring_of_eq_on_fixedField dlog_pow_eq_mul_dlog kummer_pow_mem_fixedField_and_fixed primitiveRoot_pow_smul_eq_iff p0_ap p0_k1)
open ProPGrothendieck.CurveTowers.O (eq_Z)
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK}
variable {X : CurveTowers.S.CharPTower p} {A : Subring T.KK} {r : A →+* X.E} {ρ : Y.Q →* X.F} (h : p0B T v D x X A r ρ)
  {γ n : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p γ (n + 1) Y.Q} {V : Fin (n + 1) → ValuationSubring T.KK} {C : Fin (n + 1) → ValuationSubring X.E} {ζ : ℕ → Qb p} {O : OpenSubgroup Y.Q} {y : T.KK}
variable (S V C ζ) in
structure p0C : Prop where
  kv : ∀ i d, Kv (T.af d) (V i) ↔ d ∈ Set.range (S.c i)
  br : ∀ V' d, IsPlaceTrivialOnConstants (Qb p) V' → d ≠ 1 → Kv (T.af d) V' → ∃ i q, ∀ a, T.af q a ∈ V' ↔ a ∈ V i
  u : ∀ i, p0U h (V i) (C i)
  ds : CurveTowers.A.H.PlacesInDistinctOrbits X ⊤ C
  cu : ∀ i q, cu S i q ∈ DistinguishedElements T v
  ze : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m
variable {h} (c : p0C h S V C ζ)
include c
variable (ku : CurveTowers.A.P.OrdinaryKummerFormExists) (o : DistinguishedElements T v ⊆ O)
include ku o
variable (g0 : γ ≠ 0) (rc : ClassesWithTwoPoles₂)
include g0 rc
end ProPGrothendieck.CurveTowers.W
