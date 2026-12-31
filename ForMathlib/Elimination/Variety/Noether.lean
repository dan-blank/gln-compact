import ForMathlib.Field.Transcendence.AlgebraicIndependent
import ForMathlib.Polynomial.Homogeneous.Direction
import ForMathlib.Polynomial.Divisibility.Relations

open Set

namespace MvPolynomial

variable {K A ι τ : Type*} [Field K] [CommRing A] [Algebra K A]

theorem finrank_restrictTotalDegree (K τ : Type*) [CommRing K] [Nontrivial K] [Fintype τ] (d : ℕ) :
    Module.finrank K (restrictTotalDegree τ K d) =
      (d + Fintype.card τ).choose (Fintype.card τ) := by
  classical
  have exponents : {m : τ →₀ ℕ | (m.sum fun _ e => e) ≤ d} =
      (Finset.range (d + 1)).biUnion fun k => (Finset.univ : Finset τ).finsuppAntidiag k := by
    ext m
    simp [Finsupp.sum_fintype]
  calc Module.finrank K (restrictTotalDegree τ K d)
      = {m : τ →₀ ℕ | (m.sum fun _ e => e) ≤ d}.ncard :=
        Module.finrank_eq_nat_card_basis (basisRestrictSupport K _)
    _ = ∑ k ∈ Finset.range (d + 1), ((Finset.univ : Finset τ).finsuppAntidiag k).card := by
        rw [exponents, ncard_coe_finset, Finset.card_biUnion]
        intro k _ l _ hkl
        simp +contextual [Function.onFun, Finset.disjoint_left, hkl]
    _ = ∑ k ∈ Finset.range (d + 1), (Fintype.card τ).multichoose k := by
        simp only [Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ]
    _ = (d + Fintype.card τ).choose (Fintype.card τ) := Nat.sum_range_multichoose _ _

theorem _root_.Nat.choose_mul_add_le_pow_mul_choose {g : ℕ} (hg : 1 ≤ g) (d n : ℕ) :
    (g * d + n).choose n ≤ g ^ n * (d + n).choose n := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine Nat.le_of_mul_le_mul_right ?_ n.succ_pos
    grw [← add_assoc, ← add_assoc, mul_assoc, ← Nat.add_one_mul_choose_eq,
      ← Nat.add_one_mul_choose_eq,
      ih, show g * d + n + 1 ≤ g * (d + n + 1) by nlinarith]
    exact le_of_eq (by ring)

theorem perron_exists_relation_totalDegree_le [Fintype ι] [Fintype τ] {g : ℕ} (hg : 1 ≤ g)
    {f : ι → MvPolynomial τ K} (deg : ∀ i, (f i).totalDegree ≤ g)
    (card : Fintype.card ι = Fintype.card τ + 1) : ∃ W : MvPolynomial ι K, W ≠ 0 ∧
      W.totalDegree ≤ (Fintype.card τ + 1) * g ^ Fintype.card τ ∧ aeval f W = 0 := by
  set n := Fintype.card τ
  set D := (n + 1) * g ^ n
  have maps : ∀ W ∈ restrictTotalDegree ι K D,
      (aeval f).toLinearMap W ∈ restrictTotalDegree τ K (g * D) := by
    simp only [mem_restrictTotalDegree]
    exact fun W hW ↦ (totalDegree_aeval_le_mul deg W).trans (by grw [hW, mul_comm])
  have smaller : Module.finrank K (restrictTotalDegree τ K (g * D)) <
      Module.finrank K (restrictTotalDegree ι K D) := by
    rw [finrank_restrictTotalDegree, finrank_restrictTotalDegree, card]
    refine Nat.lt_of_mul_lt_mul_right (a := n + 1) ?_
    calc (g * D + n).choose n * (n + 1)
        ≤ g ^ n * (D + n).choose n * (n + 1) := by
          gcongr
          exact Nat.choose_mul_add_le_pow_mul_choose hg D n
      _ = D * (D + n).choose n := by ring
      _ < (D + n + 1) * (D + n).choose n :=
          Nat.mul_lt_mul_of_pos_right (by omega) (Nat.choose_pos (by omega))
      _ = (D + (n + 1)).choose (n + 1) * (n + 1) := Nat.add_one_mul_choose_eq (D + n) n
  obtain ⟨⟨W, degree_le⟩, root, ne_zero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := (aeval f).toLinearMap.restrict maps) smaller)
  exact ⟨W, by simpa using ne_zero, (mem_restrictTotalDegree ι D W).mp degree_le,
    congrArg Subtype.val root⟩

end MvPolynomial
