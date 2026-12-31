import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ClassicalPointWeights.Pow
open Polynomial

variable {N : ℕ}

def comp {K : Type} [CommRing K] (N : ℕ) (q : K[X]) : Matrix (Fin N) (Fin N) K :=
  Matrix.of fun i k => if k.1 + 1 = N then -q.coeff i else if i.1 = k.1 + 1 then 1 else 0

theorem comp_charpoly {K : Type} [Field K] (q : K[X]) (hq : q.Monic) (hd : q.natDegree = N) :
    (comp N q).charpoly = q := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [hq.natDegree_eq_zero.1 hd]; simp [Matrix.charpoly]
  set Cm := comp N q with hC
  let e0 : Fin N → K := Pi.single ⟨0, hN⟩ 1
  have hpow : ∀ i : Fin N, Matrix.mulVec (Cm ^ (i : ℕ)) e0 = Pi.single i 1 := by
    rintro ⟨i, hi⟩
    induction i with
    | zero => rw [pow_zero, Matrix.one_mulVec]
    | succ i ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih (by omega), Matrix.mulVec_single_one]
      ext l
      simp [Cm, comp, Pi.single_apply, Fin.ext_iff, show i + 1 ≠ N by omega]
  have htop : Matrix.mulVec (Cm ^ N) e0 = fun l : Fin N => -q.coeff l := by
    refine (congrArg (fun j => Matrix.mulVec (Cm ^ j) e0) (show N = (N - 1) + 1 by omega)).trans ?_
    rw [pow_succ', ← Matrix.mulVec_mulVec, hpow ⟨N - 1, by omega⟩, Matrix.mulVec_single_one]
    ext l
    simp [Cm, comp, show N - 1 + 1 = N by omega]
  have hev : ∀ s : K[X], s.natDegree ≤ N →
      Matrix.mulVec (aeval Cm s) e0 = (fun l : Fin N => s.coeff l) + s.coeff N • fun l : Fin N => -q.coeff l := by
    intro s hs
    rw [aeval_eq_sum_range' (n := N + 1) (by omega), Matrix.sum_mulVec, Finset.sum_range_succ, Finset.sum_range, Matrix.smul_mulVec, htop]
    congr 1
    simp only [Matrix.smul_mulVec, hpow]
    ext l
    simp [Finset.sum_apply, Pi.single_apply]
  have hq0 : aeval Cm q = 0 := by
    have h0 : Matrix.mulVec (aeval Cm q) e0 = 0 := by
      rw [hev q hd.le, show q.coeff N = 1 by rw [← hd]; exact hq, one_smul]
      ext l; simp
    refine Matrix.ext_of_mulVec_single fun i => ?_
    rw [← hpow i, Matrix.mulVec_mulVec, show aeval Cm q * Cm ^ (i : ℕ) = Cm ^ (i : ℕ) * aeval Cm q from by
      have hX : Cm ^ (i : ℕ) = aeval Cm ((X : K[X]) ^ (i : ℕ)) := by simp
      rw [hX, ← map_mul, ← map_mul, mul_comm]]
    rw [← Matrix.mulVec_mulVec, h0]
    simp
  by_contra hne
  have hdeg : (Cm.charpoly - q).natDegree ≤ N := by
    refine (natDegree_sub_le _ _).trans ?_
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, hd, max_self]
  have hN0 : (Cm.charpoly - q).coeff N = 0 := by
    have h1 : Cm.charpoly.coeff N = 1 := by
      have := Matrix.charpoly_natDegree_eq_dim Cm
      rw [Fintype.card_fin] at this
      exact (congrArg Cm.charpoly.coeff this.symm).trans Cm.charpoly_monic
    have h2 : q.coeff N = 1 := by rw [← hd]; exact hq
    rw [coeff_sub, h1, h2, sub_self]
  have h := hev _ hdeg
  rw [hN0, zero_smul, add_zero, map_sub, Matrix.aeval_self_charpoly, hq0, sub_zero, Matrix.zero_mulVec] at h
  apply hne
  rw [← sub_eq_zero]
  ext l
  rcases lt_trichotomy l N with hl | rfl | hl
  · simpa using (congrFun h ⟨l, hl⟩).symm
  · simpa using hN0
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem comp_continuous {X K : Type} [TopologicalSpace X] [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] (q : X → K[X])
    (h : ∀ j < N, Continuous fun x => (q x).coeff j) : Continuous fun x => comp N (q x) := by
  refine continuous_matrix fun i k => ?_
  simp only [comp, Matrix.of_apply]
  split
  · exact (h i i.2).neg
  · exact continuous_const

end ArtinAllFieldsProofs.ClassicalPointWeights.Pow
