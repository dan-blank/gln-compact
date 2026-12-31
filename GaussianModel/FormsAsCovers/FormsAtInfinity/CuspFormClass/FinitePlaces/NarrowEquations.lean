import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.FinitePlaces.ThickComplexes
import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Line.Tower
import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Inverse.PolytopeSlices

namespace FormsAsCovers.Infinity.True.Finite

open Grand Grand.Variety Grand.Limit GaussianFoundations.Laurent QuaternionForms Filter Topology Tests Tests.Sec Tests.Tower
open FormsAsCovers.Graph (Meets IsDivisor)
open Near.Copy (whole isWhole)

variable {K X P : Type} [OpField K] {d : ℕ}

theorem exists_denominator {E ι : Type} [AddCommGroup E] [Module ℚ E] [Fintype ι] {Y : Variety K E d} (x : ι → Cen Y) {N D : Val E → ℝ} {V}
    (le : ∀ ξ ∈ V, ∀ i, (x i).1 • ξ ∈ Y.Γ D) (l : 2 * Rk (Y.Γ N) V < Rk (Y.Γ N) ⊥) : ∃ s ∈ Y.𝒜 N, IsUnit s ∧ ∀ i, x i * s ∈ Y.𝒜 D := by
  classical
  obtain ⟨b, q, m, e, r, z⟩ := exists_greatest (X := Y) (fun k (j : Option ι) => j.elim (-(x k).1) fun j => if j = k then 1 else 0) (·.elim N fun _ => D) none
  have small : ‖q‖ ≤ (2 ^ 1)⁻¹ := le_of_not_ge fun big => l.not_ge <| by
    obtain ⟨c, -, r, e⟩ := exists_half Y N 1
    grw [← e, reach_const_le (r ▸ big), Sec.reach, Rk.map_bot, ← Rk.self_inf _ V, pow_one]
    gcongr 2 * Rk _ ?_
    exact fun ξ ⟨m, n⟩ => z (·.elim ξ fun i => (x i).1 • ξ) (Option.forall.2 ⟨m, le ξ n⟩) (by simp)
  let Z : Submodule (UltraPower K late)ᵐᵒᵖ Y.Lim := {
    carrier := {s | s ∈ Y.𝒜 N ∧ ∀ i, x i * s ∈ Y.𝒜 D}
    zero_mem' := by simp
    add_mem' a b := ⟨add_mem a.1 b.1, fun i => mul_add (x i).1 .. ▸ add_mem (a.2 i) (b.2 i)⟩
    smul_mem' c _ a := ⟨by simpa using Y.mul_mem a.1 (Y.const_mem c.unop), fun i => by simpa [mul_assoc] using Y.mul_mem (a.2 i) (Y.const_mem c.unop)⟩ }
  replace m : b none ∈ Z := ⟨m none, fun i => Set.mem_of_eq_of_mem (by simpa [neg_add_eq_zero] using e i) (m (some i))⟩
  generalize b none = y at m r
  obtain ⟨w, reg⟩ := OpField.regular y
  have idem : y * w * (y * w) = y * w := by rw [← mul_assoc, reg]
  obtain ⟨γ, e⟩ := exists_rank_mul_const (UltraPower K late) (1 - y * w) y
  obtain ⟨s, mem, dvd⟩ := exists_sample (UltraPower K late) (Set.toFinite {y, emb _ Y.Lim γ * y})
  obtain ⟨⟨u, a⟩, v, b⟩ : s ∣ y ∧ s ∣ emb _ Y.Lim γ * y := by simpa using dvd
  have := rank_mul_le_left ((1 - y * w) * s) v
  rw [mul_assoc, ← b, ← mul_assoc, e, rank_one_sub_mul idem (x := s) (y := u * w) (by rw [← mul_assoc, ← a]), rank_one_sub idem, rank_mul_quasi reg,
    min_eq_left (by linarith)] at this
  obtain ⟨c, o, unit⟩ := exists_isUnit_add (UltraPower K late) s
  replace mem : s ∈ Z := Submodule.span_le.2 (Set.pair_subset m ⟨by simpa using Y.mul_mem (Y.const_mem γ) m.1, fun i => by
    simpa only [zero_add, ← mul_assoc, Subring.mem_center_iff.1 (x i).2] using Y.mul_mem (Y.const_mem γ) (m.2 i)⟩) mem
  exact ⟨s, mem.1, by simpa [show c = 0 from norm_le_zero_iff.1 (by linarith)] using unit, mem.2⟩

variable [Algebra ℚ K]

open Finset RamanujanBound in
theorem exists_narrow {T : Tests.Tower K d X} {N A B} (n : N ∈ T.space.Convex) (a : A ∈ T.space.Convex) (b : B ∈ T.space.Convex) (pos : 0 < T.vol N)
    (small : 2 * ((d + 1) * (T.vol ((A + N) ⊔ B) - T.vol B)) < T.vol N) :
    ∃ s ∈ T.sec N, IsUnit s ∧ ∀ U ∈ T.space.Convex, ∀ V, V + B ≤ U + A → ∀ t ∈ T.sec V, t * s ∈ T.sec U := by
  obtain ⟨_, ⟨L, x, l, par, rfl⟩, -⟩ := T.whole.params a
  obtain ⟨⟨Q, n⟩, D, b⟩ := And.intro n b
  have : ∀ᶠ j in late, ∃ s ∈ (T.X j).𝒜 (Q j), IsUnit s ∧ ∀ i, x j i * s ∈ (T.X j).𝒜 (D j) := by
    have lim := ENNReal.Tendsto.const_mul (a := 2) (ENNReal.Tendsto.const_mul (a := (d + 1 : ℕ)) (tendsto_Rk (T.sup (T.add l n) b) b le_sup_right) (by simp)) (by simp)
    filter_upwards [lim.eventually_lt (ENNReal.tendsto_ofReal (T.tendsto n)) (by
      rwa [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_lt_ofReal_iff pos,
        Nat.cast_succ])] with j lt
    refine exists_denominator (x j) (V := ⨅ i, ((T.X j).Γ (D j)).comap ((T.X j).act (x j i))) (by simp) (lt_of_le_of_lt ?_ (lt.trans_eq (Rk_Γ ..).symm))
    gcongr
    refine (Rk.iInf_le_sum ..).trans ((sum_le_card_nsmul _ _ _ fun i _ => (Rk.map_left ..).ge.trans
      (Rk.mono_left ((map_le_Γ ((par j).mem i) _).trans ((T.X j).Γ_mono (le_sup_left (b := D j)))))).trans (by simp))
  obtain ⟨s, unit, m⟩ : ∃ s : T.Ring, IsUnit s ∧ ∀ᶠ j in late, s j ∈ (T.X j).𝒜 (Q j) ∧ ∀ i, x j i * s j ∈ (T.X j).𝒜 (D j) := by
    obtain ⟨s, m⟩ := (skolem (α := fun j => (T.X j).Limˣ) (P := fun j s => s.1 ∈ (T.X j).𝒜 (Q j) ∧ ∀ i, x j i * s.1 ∈ (T.X j).𝒜 (D j))).1
      (this.mono fun _ ⟨_, m, u, k⟩ => ⟨u.unit, m, k⟩)
    exact ⟨(s ·), Pi.isUnit_iff.2 fun _ => Units.isUnit _, m⟩
  have mem {U Q} {t : T.Ring} (n : T.Near U Q) (m : ∀ᶠ j in late, t j ∈ (T.X j).𝒜 (Q j)) : t ∈ T.sec U :=
    (mem_sec n).2 fun _ R _ => tendsto_const_nhds.congr' (m.mono fun j m => (Rk.eq_zero (map_le_Γ m (R j))).symm)
  refine ⟨s, mem n (m.mono fun _ => And.left), unit, fun U ⟨_, u⟩ V le t k => ?_⟩
  let y i := scalar (T := T) (x · i)
  obtain ⟨c, mc, e⟩ := koszul par l u (c := Koszul.d y fun S => if S = ∅ then t * s else 0) (fun S => sum_mem fun i o => zsmul_mem (by
    dsimp only; split
    · rw [← card_erase_add_one o, ‹S.erase i = ∅›, ← mul_smul_comm]
      exact sec_mono (by simpa using le) (mul_mem_sec k (mem b (m.mono fun _ m => m.2 i)))
    · rw [smul_zero]; exact zero_mem _) _) (Koszul.d_d ..)
  convert mc ∅ using 1; simp
  funext j
  obtain ⟨b, one⟩ := (par j).exists_one (T.polytope l j)
  rw [← one_mul (c ∅ j), ← one_mul ((t * s) j), ← one, sum_mul, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have : y i • c ∅ = y i • (t * s) := by
    have k {C M : Type} [CommRing C] [AddCommGroup M] [Module C M] (y : _ → C) (c : _ → M) : Koszul.d y c {i} = y i • c ∅ := by simp [Koszul.d, Koszul.sign, filter_singleton]
    simpa only [y, k, ↓reduceIte] using congrFun e {i}
  rw [← Subring.mem_center_iff.1 (x j i).2, mul_assoc, mul_assoc]
  exact congrArg _ (congrFun this j).symm

variable [Meets d P] {S : ℕ → Tests.Stage K P} {u : P → ℝ}

end FormsAsCovers.Infinity.True.Finite
