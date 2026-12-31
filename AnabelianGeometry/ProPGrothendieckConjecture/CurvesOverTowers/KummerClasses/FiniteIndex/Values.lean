import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.CuspMatching.CuspRemoval.Levels
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.UnitRoots.OneLevel
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.Eigenvectors

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter Polynomial ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal PadicInt
open scoped Topology Pointwise
section
variable {p l : ℕ} [hp : Fact p.Prime] [hl : Fact l.Prime]
theorem exists_ringHom_prod_zmod_chineseRemainder (h : l ≠ p) (k m M : ℕ) (e : M = l ^ k * p ^ m) : ∃ c : ℤ_[p] × ℤ_[l] →+* ZMod M, ∀ x y x' y', c (x, y) = c (x', y') ↔ (p : ℤ_[p]) ^ m ∣ x - x' ∧ (l : ℤ_[l]) ^ k ∣ y - y' := by
  subst e
  refine ⟨(ZMod.chineseRemainder (Nat.coprime_pow_primes k m hl.out hp.out h)).symm.toRingHom.comp (((toZModPow k).comp (RingHom.snd _ _)).prod ((toZModPow m).comp (RingHom.fst _ _))), fun x y x' y' => ?_⟩
  rw [← Ideal.mem_span_singleton, ← Ideal.mem_span_singleton, ← ker_toZModPow, ← ker_toZModPow, RingHom.sub_mem_ker_iff, RingHom.sub_mem_ker_iff, and_comm]
  simp
variable {X X' : ClosedCurveField p} {A U : CurveWithCusps X} {A' U' : CurveWithCusps X'} {R : Subgroup (X.Au × X'.Au)} {n : ℕ} {G : Type} [Group G] {N : Subgroup G} (φ : G →* X.Au)
theorem Hm_pair_congruence_class {e f} (he : A.IsPadicClass p e) (hf : A.IsPadicClass l f) {M k m : ℕ} (c : ℤ_[p] × ℤ_[l] →+* ZMod M) (hc : ∀ x y x' y', c (x, y) = c (x', y') ↔ (p : ℤ_[p]) ^ m ∣ x - x' ∧ (l : ℤ_[l]) ^ k ∣ y - y') :
    A.IsHomExtendedByZero (pure 0) fun s => c (e s, f s) := by
  refine ⟨fun s a u b => by beta_reduce; rw [← map_add, he.1 s a u b, hf.1 s a u b]; rfl, fun s a => by beta_reduce; rw [he.2.1 s a, hf.2.1 s a]; exact map_zero c, fun W w => ?_⟩
  obtain ⟨H, ⟨a, ⟨S, a1, a2⟩, a3⟩, b⟩ := l1_op he m
  obtain ⟨H', ⟨-, ⟨S', c1, c2⟩, c3⟩, b'⟩ := l1_op hf k
  refine ⟨H ⊓ H', ⟨inf_le_left.trans a, ⟨S ∪ S', a1.union c1, fun s o => ⟨a2 s (Fx_le_Fx_of_subset (by grind) o), c2 s (Fx_le_Fx_of_subset (by grind) o)⟩⟩, fun V x y s z v => ⟨a3 V x y s z v, c3 V x y s z v⟩⟩, fun s o => ?_⟩
  have : c (e s, f s) = 0 := ((hc _ _ 0 0).2 (by
    rw [sub_zero, sub_zero, ← Ideal.mem_span_singleton, ← Ideal.mem_span_singleton, ← ker_toZModPow, ← ker_toZModPow]
    exact ⟨b s o.1, b' s o.2⟩)).trans (map_zero c)
  exact Set.mem_of_eq_of_mem this (mem_pure.1 w)
variable {η : ℕ → Qb p} {e : X.Au → ℤ_[p]} {f : X.Au → ℤ_[l]}
end
end ProPGrothendieck.CurvesOverTowers
