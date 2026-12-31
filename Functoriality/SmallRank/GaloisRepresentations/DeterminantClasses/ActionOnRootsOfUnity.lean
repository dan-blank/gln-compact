import Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.MonomialRepresentation
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.BigResidualImageStatement
import Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.NondeformingTorsionPoint
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.Q
open PolarisedDeformation DworkFamily
namespace GaussPeriodGaloisAction
variable {n N : ℕ}

lemma orth {ζ : Qb} (hζ : IsPrimitiveRoot ζ N) (y : ℕ) :
    ∑ k ∈ Finset.range N, (ζ ^ y) ^ k = if N ∣ y then (N : Qb) else 0 := by
  split_ifs with h
  · have : ζ ^ y = 1 := (hζ.pow_eq_one_iff_dvd y).2 h
    simp [this]
  · have h1 : ζ ^ y ≠ 1 := fun e => h ((hζ.pow_eq_one_iff_dvd y).1 e)
    rw [geom_sum_eq h1, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self, zero_div]

lemma mem_of_period {u a : ℕ} (hN : 0 < N) (hn : 0 < n) {ζ : Qb} (hζ : IsPrimitiveRoot ζ N)
    (h : ∀ k : ℕ, ∑ j ∈ Finset.range n, (ζ ^ (a * k)) ^ (u ^ j) = ∑ j ∈ Finset.range n, (ζ ^ k) ^ (u ^ j)) :
    ∃ j < n, (a : ZMod N) = (u : ZMod N) ^ j := by
  obtain ⟨c, hc⟩ : ∃ c, N ∣ c + a := by
    refine ⟨(N - 1) * a, ⟨a, ?_⟩⟩
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  have key : ∑ j ∈ Finset.range n, (if N ∣ c + a * u ^ j then (N : Qb) else 0) =
      ∑ j ∈ Finset.range n, (if N ∣ c + u ^ j then (N : Qb) else 0) := by
    simp only [← orth hζ]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.range n)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := congrArg (fun x => ζ ^ (c * k) * x) (h k)
    simp only [Finset.mul_sum] at this
    convert this using 2 <;> ring
  by_contra hno
  push Not at hno
  have z : ∀ j ∈ Finset.range n, ¬ N ∣ c + u ^ j := fun j hj d => by
    refine hno j (Finset.mem_range.1 hj) ?_
    have e1 : ((c + a : ℕ) : ZMod N) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hc
    have e2 : ((c + u ^ j : ℕ) : ZMod N) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 d
    push_cast at e1 e2
    exact (add_left_cancel (e1.trans e2.symm))
  rw [Finset.sum_eq_zero (s := Finset.range n) (f := fun j => if N ∣ c + u ^ j then (N : Qb) else 0)
    fun j hj => if_neg (z j hj)] at key
  have pos : ∀ j ∈ Finset.range n, (0 : ℝ) ≤ (if N ∣ c + a * u ^ j then (N : ℝ) else 0) := fun j _ => by
    split_ifs <;> positivity
  have e0 : (0 : ℝ) < ∑ j ∈ Finset.range n, (if N ∣ c + a * u ^ j then (N : ℝ) else 0) := by
    refine Finset.sum_pos' pos ⟨0, Finset.mem_range.2 hn, ?_⟩
    rw [if_pos (by simpa using hc)]
    exact_mod_cast hN
  have e1 : ((∑ j ∈ Finset.range n, (if N ∣ c + a * u ^ j then N else 0) : ℕ) : Qb) = 0 := by
    rw [← key]; push_cast; rfl
  have e2 : ∑ j ∈ Finset.range n, (if N ∣ c + a * u ^ j then N else 0) = 0 := by exact_mod_cast e1
  have e3 : ((∑ j ∈ Finset.range n, (if N ∣ c + a * u ^ j then N else 0) : ℕ) : ℝ) = 0 := by rw [e2]; simp
  push_cast at e3
  exact e0.ne' e3

lemma act_K0 {u : ℕ} (hN : 0 < N) (hn : 0 < n) {g : G} (hg : g ∈ Gal (K0 N n u)) :
    ∃ (a j : ℕ), j < n ∧ (a : ZMod N) = (u : ZMod N) ^ j ∧ ∀ z : Qb, z ^ N = 1 → g z = z ^ a := by
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb N
  have hw : (g ζ) ^ N = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
  obtain ⟨a, -, ha⟩ := hζ.eq_pow_of_pow_eq_one hw
  have hz : ∀ z : Qb, z ^ N = 1 → g z = z ^ a := fun z hz => by
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
    rw [map_pow, ← ha, ← pow_mul, ← pow_mul, mul_comm]
  obtain ⟨j, hj, e⟩ := mem_of_period (u := u) (a := a) hN hn hζ fun k => by
    have hk : (ζ ^ k) ^ N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    have hm : (∑ j ∈ Finset.range n, (ζ ^ k) ^ (u ^ j)) ∈ K0 N n u :=
      IntermediateField.subset_adjoin ℚ _ ⟨ζ ^ k, hk, rfl⟩
    have := mem_Gal.1 hg _ hm
    rw [map_sum] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_pow, hz _ hk]
    simp only [← pow_mul]
    ring_nf
  exact ⟨a, j, hj, e, hz⟩

lemma pow_act {g : G} {a : ℕ} (h : ∀ z : Qb, z ^ N = 1 → g z = z ^ a) {z : Qb} (hz : z ^ N = 1) (m : ℕ) :
    (g ^ m) z = z ^ a ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, h z hz, ← pow_mul, pow_succ']

lemma sig_inj {u : ℕ} (hN : 0 < N) (hu : orderOf (u : ZMod N) = n) {σ : Fin n → G}
    (hσ : ∀ i : Fin n, ActsOnRootsOfUnityByPow N (σ i) ((u : ZMod N) ^ i.val)) {i j : Fin n}
    (h : (σ i)⁻¹ * σ j ∈ Gal (cyc N)) : i = j := by
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb N
  have h1 := mem_Gal_cyc.1 h ζ hζ.pow_eq_one
  have h2 : σ j ζ = σ i ζ := by
    have := congrArg (σ i) h1
    rwa [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply] at this
  rw [hσ j ζ hζ.pow_eq_one, hσ i ζ hζ.pow_eq_one] at h2
  have h3 := hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h2
  have h4 : (u : ZMod N) ^ j.val = (u : ZMod N) ^ i.val := ZMod.val_injective N h3
  have h5 := pow_injOn_Iio_orderOf (x := (u : ZMod N)) (by simp [hu])
    (by simp [hu]) h4
  exact (Fin.ext h5).symm

end GaussPeriodGaloisAction
end DworkFamily.Q
end
end
