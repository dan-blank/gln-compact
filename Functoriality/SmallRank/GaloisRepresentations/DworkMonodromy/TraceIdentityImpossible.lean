import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.TwistedCountsIntegral
import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.Statement
section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField DworkFamily DworkFamily.M DworkFamily.M.TwistedCountIntegrality DworkFamily.M.FiniteSubfieldCharSum Finset
open scoped Classical
noncomputable section
namespace TotallyRealModularity.D.l
attribute [local instance] Ideal.Quotient.field
variable {p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {N n u Q : ℕ} {P : Ideal Zb}

lemma mem_S [hP : P.IsMaximal] (hQ : 1 < Q) {x : Zb ⧸ P} : x ∈ rt (Zb ⧸ P) (Q - 1) ↔ x ∈ FQx P Q := by
  rw [mem_rootsFinset (by omega)]
  refine ⟨fun h => ⟨?_, fun h0 => ?_⟩, root_of_mem hP hQ⟩
  · rw [show Q = Q - 1 + 1 by omega, pow_succ, h, one_mul]
  · rw [h0, zero_pow (by omega)] at h; exact zero_ne_one h

lemma x_div (hs : Std (4 * N) P Q) {d e : ℕ} (hde : 4 * N = d * e) (he : 0 < e) {x : Zb ⧸ P} (hx : x ∈ FQx P Q) :
    rs p (j (chr d P Q x)) = rs p (j (chr (4 * N) P Q x)) ^ e := by
  rw [chr_div hs hde he hx, residueMap_embedding_pow (in_chr _ _ _ _)]

lemma ch [hP : P.IsMaximal] (hN : 0 < N) (hs : Std (4 * N) P Q) :
    Ch N Q fun x : Zb ⧸ P => rs p (j (chr (4 * N) P Q x)) := by
  have D := dat P (by omega : 1 < 4 * N) hs
  have hQ := hs.2.2.1
  have h2 : ((2 : ℕ) : Zb) ∉ P := nat_notMem_of_mul (b := 2 * N) (by rw [← mul_assoc]; exact hs.2.1)
  have e : ∀ x ∈ rt (Zb ⧸ P) (Q - 1), rs p (j (chr (4 * N) P Q x)) ^ (2 * N) =
      rs p (j (tch 2 P (x ^ ((Q - 1) / 2)))) := fun x hx =>
    (x_div hs (d := 2) (by ring) (by omega) ((mem_S hQ).1 hx)).symm
  refine ⟨fun h => h2 (Ideal.Quotient.eq_zero_iff_mem.1 (by rw [map_natCast]; exact_mod_cast h)), fun x hx y hy => ?_, fun x hx => ?_,
    fun x hx h => ?_, fun x hx h => ?_⟩
  · rw [← residueMap_embedding_mul (in_chr _ _ _ _) (in_chr _ _ _ _)]
    exact congrArg (fun z => rs p (j z)) (D.chi_mul hx hy)
  · rw [← residueMap_embedding_pow (in_chr _ _ _ _), chr_pow_m hs ((mem_S hQ).1 hx), residueMap_embedding_one]
  · have := teichmuller_mk_eq P h2 (z := 1) (by simp)
    rw [map_one] at this
    rw [e x hx, h, this]; simpa using (residueMap_embedding_one (j := j))
  · have := teichmuller_mk_eq P h2 (z := -1) (by simp)
    rw [map_neg, map_one] at this
    rw [e x hx, h, this, ← residueMap_embedding_one (j := j), ← residueMap_embedding_neg in_one]; simp

end TotallyRealModularity.D.l
end
end
