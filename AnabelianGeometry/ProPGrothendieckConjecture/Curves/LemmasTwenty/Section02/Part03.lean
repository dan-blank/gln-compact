import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part08
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part05
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part58
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part59
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Inertia.ClassCount

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.B
open Filter IntermediateField ProPGrothendieck.CurveTowers.F Multiplicative
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements IsModelSubfield OrdinarySubgroupMapCondition)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
theorem b3_lt {A B : Type} [Field A] [Field B] (f : A →+* B) (V : ValuationSubring B) (y : A) : (V.comap f).valuation y < 1 ↔ V.valuation (f y) < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, map_eq_zero, ValuationSubring.mem_comap, map_inv₀]
theorem b3_cyc {G K : Type} [Group G] [Field K] (ψ : G →* K) {m k : ℕ} (h : ∀ g, ψ g ^ p ^ m = 1) {d : G} (hd : IsPrimitiveRoot (ψ d) (p ^ (k + 1))) :
    ∃ g j, IsPrimitiveRoot (ψ g) (p ^ (k + j + 1)) ∧ (∀ x, ψ x ^ p ^ (k + j + 1) = 1) ∧ ψ (g ^ p ^ j) = ψ d := by
  classical
  have ex : ∃ m, ∀ g, ψ g ^ p ^ m = 1 := ⟨m, h⟩
  have a := Nat.find_spec ex
  obtain ⟨j, e⟩ := Nat.exists_eq_add_of_lt (show k < _ from (Nat.pow_dvd_pow_iff_le_right hp.1.one_lt).1 (hd.dvd_of_pow_eq_one _ (a d)))
  obtain ⟨g, hg⟩ := not_forall.1 (Nat.find_min ex (show k + j < _ by omega))
  rw [e] at a
  have pr : IsPrimitiveRoot (ψ g) (p ^ (k + j + 1)) := orderOf_eq_prime_pow hg (a g) ▸ IsPrimitiveRoot.orderOf _
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.1.ne_zero⟩
  obtain ⟨i, -, c, f⟩ := (pr.pow (pow_pos hp.1.pos _) (a := p ^ j) (b := p ^ (k + 1)) (by ring)).isPrimitiveRoot_iff.1 hd
  refine ⟨g ^ i, j, ?_, a, by rw [← f, map_pow, map_pow, ← pow_mul, ← pow_mul, mul_comm]⟩
  rw [map_pow]
  exact pr.pow_of_coprime i (((Nat.coprime_pow_right_iff k.succ_pos _ _).1 c).pow_right _)
variable {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q}
variable {r : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Y.Q} {l : Lw S} (P : FreeLayerGenusOne l) (O : OpenSubgroup P.P)
end ProPGrothendieck.CurveTowers.T.B
