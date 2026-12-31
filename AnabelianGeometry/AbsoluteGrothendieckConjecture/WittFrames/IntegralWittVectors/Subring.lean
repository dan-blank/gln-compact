import AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.IntermediateStatements

namespace AbsoluteGrothendieck.WittFrames.IntegralWittVectors
noncomputable section
open WittVector
variable {p : ℕ} [Fact p.Prime]

section Ring
variable {K : Type} [CommRing K]

theorem trunc_eq_iff (ν : ℕ) (x y : WittVector p K) :
    truncate ν x = truncate ν y ↔ ∀ n : ℕ, n < ν → x.coeff n = y.coeff n := by
  constructor
  · intro h n hn
    have := congrArg (TruncatedWittVector.coeff (⟨n, hn⟩ : Fin ν)) h
    simpa only [coeff_truncate] using this
  · intro h
    ext i
    simpa only [coeff_truncate] using h i i.2

variable (p) in
def WittSubringOfCoeffs (S : Subring K) : Subring (WittVector p K) := (WittVector.map S.subtype).range

theorem mem_wittSubringOfCoeffs {S : Subring K} {x : WittVector p K} : x ∈ WittSubringOfCoeffs p S ↔ ∀ n : ℕ, x.coeff n ∈ S := by
  constructor
  · rintro ⟨y, rfl⟩ n
    rw [map_coeff]; exact (y.coeff n).2
  · intro h
    refine ⟨WittVector.mk p fun n => ⟨x.coeff n, h n⟩, ?_⟩
    ext n
    rw [map_coeff]; rfl

variable (p) in
def WittSubringOfLowCoeffs (S : Subring K) (ν : ℕ) : Subring (WittVector p K) :=
  ((WittSubringOfCoeffs p S).map (truncate ν)).comap (truncate ν)

theorem mem_wittSubringOfLowCoeffs {S : Subring K} {ν : ℕ} {x : WittVector p K} :
    x ∈ WittSubringOfLowCoeffs p S ν ↔ ∀ n : ℕ, n < ν → x.coeff n ∈ S := by
  constructor
  · rintro ⟨y, hy, hxy⟩ n hn
    rw [← (trunc_eq_iff ν y x).1 hxy n hn]
    exact mem_wittSubringOfCoeffs.1 hy n
  · intro h
    refine ⟨WittVector.mk p fun n => if n < ν then x.coeff n else 0, mem_wittSubringOfCoeffs.2 fun n => ?_, ?_⟩
    · show (if n < ν then x.coeff n else 0) ∈ S
      split_ifs with hn
      · exact h n hn
      · exact S.zero_mem
    · refine (trunc_eq_iff ν _ _).2 fun n hn => ?_
      show (if n < ν then x.coeff n else 0) = _
      rw [if_pos hn]

theorem mem_wittSubringOfCoeffs_iff_forall_lowCoeffs {S : Subring K} {x : WittVector p K} : x ∈ WittSubringOfCoeffs p S ↔ ∀ ν : ℕ, x ∈ WittSubringOfLowCoeffs p S ν := by
  simp only [mem_wittSubringOfCoeffs, mem_wittSubringOfLowCoeffs]
  exact ⟨fun h _ n _ => h n, fun h n => h (n + 1) n (Nat.lt_succ_self n)⟩

theorem wittSubring_le_truncatedWittSubring (S : Subring K) (ν : ℕ) : WittSubringOfCoeffs p S ≤ WittSubringOfLowCoeffs p S ν := fun _ hx => mem_wittSubringOfCoeffs_iff_forall_lowCoeffs.1 hx ν

theorem mem_wittSubringOfLowCoeffs_congr {S : Subring K} {ν : ℕ} {x y : WittVector p K} (h : truncate ν x = truncate ν y) :
    x ∈ WittSubringOfLowCoeffs p S ν ↔ y ∈ WittSubringOfLowCoeffs p S ν := by
  simp only [WittSubringOfLowCoeffs, Subring.mem_comap, h]

theorem coeff_add_low (ν : ℕ) (x y : WittVector p K) (hy : ∀ n : ℕ, n < ν → y.coeff n = 0)
    (n : ℕ) (hn : n < ν) : (x + y).coeff n = x.coeff n := by
  refine (trunc_eq_iff ν _ _).1 ?_ n hn
  have : truncate ν y = truncate ν (0 : WittVector p K) :=
    (trunc_eq_iff ν _ _).2 fun m hm => by rw [hy m hm, zero_coeff]
  rw [map_add, this, map_zero, add_zero]

theorem ppow_mul_coeff_low [CharP K p] (ν : ℕ) (z : WittVector p K) (n : ℕ) (hn : n < ν) :
    ((p : WittVector p K) ^ ν * z).coeff n = 0 := by
  rw [mul_comm]; exact mul_pow_charP_coeff_zero z hn

theorem ppow_mul_coeff [CharP K p] (ν : ℕ) (z : WittVector p K) (m : ℕ) :
    ((p : WittVector p K) ^ ν * z).coeff (m + ν) = z.coeff m ^ p ^ ν := by
  rw [mul_comm]; exact mul_pow_charP_coeff_succ z

theorem ppow_mul_coeff_at [CharP K p] (ν : ℕ) (z : WittVector p K) :
    ((p : WittVector p K) ^ ν * z).coeff ν = z.coeff 0 ^ p ^ ν := by
  simpa using ppow_mul_coeff ν z 0

theorem exists_ppow_mul [CharP K p] [PerfectRing K p] (ν : ℕ) (x : WittVector p K)
    (hx : ∀ n : ℕ, n < ν → x.coeff n = 0) : ∃ z : WittVector p K, x = (p : WittVector p K) ^ ν * z :=
  Ideal.mem_span_singleton.1 ((mem_span_p_pow_iff_le_coeff_eq_zero x ν).2 hx)

theorem trunc_ppow_mul [CharP K p] (ν : ℕ) (z : WittVector p K) :
    truncate ν ((p : WittVector p K) ^ ν * z) = 0 := by
  rw [← map_zero (truncate (p := p) (R := K) ν)]
  exact (trunc_eq_iff ν _ _).2 fun n hn => by rw [ppow_mul_coeff_low ν z n hn, zero_coeff]

theorem trunc_succ_ppow_mul [CharP K p] (ν : ℕ) (z w : WittVector p K) (h : z.coeff 0 = w.coeff 0) :
    truncate (ν + 1) ((p : WittVector p K) ^ ν * z) = truncate (ν + 1) ((p : WittVector p K) ^ ν * w) := by
  refine (trunc_eq_iff _ _ _).2 fun n hn => ?_
  rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h1 | rfl
  · rw [ppow_mul_coeff_low ν z n h1, ppow_mul_coeff_low ν w n h1]
  · rw [ppow_mul_coeff_at, ppow_mul_coeff_at, h]

theorem add_pow_mul_mem_wittSubringOfLowCoeffs_iff [CharP K p] {S : Subring K} {ν : ℕ} {x : WittVector p K} (hx : x ∈ WittSubringOfLowCoeffs p S (ν + 1))
    (z : WittVector p K) : x + (p : WittVector p K) ^ ν * z ∈ WittSubringOfLowCoeffs p S (ν + 1) ↔ z.coeff 0 ^ p ^ ν ∈ S := by
  rw [add_mem_cancel_left hx, mem_wittSubringOfLowCoeffs]
  constructor
  · intro h; rw [← ppow_mul_coeff_at]; exact h ν (Nat.lt_succ_self ν)
  · intro h n hn
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h1 | rfl
    · rw [ppow_mul_coeff_low ν z n h1]; exact S.zero_mem
    · rw [ppow_mul_coeff_at]; exact h

theorem map_frob {L : Type} [CommRing L] [CharP K p] [CharP L p] (i : K →+* L) (x : WittVector p K) :
    WittVector.map i (frobenius x) = frobenius (WittVector.map i x) := by
  ext n
  rw [map_coeff, coeff_frobenius_charP, coeff_frobenius_charP, map_coeff, map_pow]

theorem frobenius_mem_wittSubringOfCoeffs [CharP K p] {S : Subring K} {x : WittVector p K} (hx : x ∈ WittSubringOfCoeffs p S) :
    frobenius x ∈ WittSubringOfCoeffs p S :=
  mem_wittSubringOfCoeffs.2 fun n => by rw [coeff_frobenius_charP]; exact S.pow_mem (mem_wittSubringOfCoeffs.1 hx n) p

theorem teichmuller_mem_wittSubringOfCoeffs {S : Subring K} {a : K} (ha : a ∈ S) : teichmuller p a ∈ WittSubringOfCoeffs p S :=
  mem_wittSubringOfCoeffs.2 fun n => by
    rcases n with _ | n
    · exact ha
    · rw [teichmuller_coeff_pos p a _ (Nat.succ_pos n)]; exact S.zero_mem

end Ring
end
end AbsoluteGrothendieck.WittFrames.IntegralWittVectors
