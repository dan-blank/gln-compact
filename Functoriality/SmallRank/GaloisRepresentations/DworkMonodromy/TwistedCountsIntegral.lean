import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.Statement
import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.GroupTheoryStatements
import Functoriality.SmallRank.PadicHodgeTheory.HodgeTate.Subcharacters
import Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Functoriality.SmallRank.GaloisRepresentations.Patching.MinimalLifting
import Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.IntegralHeckeEigenvalues
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open scoped Classical

noncomputable section
namespace DworkFamily.M.TwistedCountIntegrality
variable {p : ℕ} [Fact p.Prime]

def In (j : Qb →+* Ql p) (x : Qb) : Prop := j x ∈ Ol p

variable {j : Qb →+* Ql p} {x y : Qb}

lemma residueMap_eq_residue_mk {y : Ql p} (h : y ∈ Ol p) : rs p y = IsLocalRing.residue (Ol p) ⟨y, h⟩ := dif_pos h
lemma residueMap_coe_integers (y : Ol p) : rs p (y : Ql p) = IsLocalRing.residue (Ol p) y := residueMap_eq_residue_mk y.2

lemma In.add (hx : In j x) (hy : In j y) : In j (x + y) := by
  unfold In; rw [map_add]; exact add_mem hx hy
lemma In.mul (hx : In j x) (hy : In j y) : In j (x * y) := by
  unfold In; rw [map_mul]; exact mul_mem hx hy
lemma In.neg (hx : In j x) : In j (-x) := by
  unfold In; rw [map_neg]; exact neg_mem hx
lemma In.pow (hx : In j x) (k : ℕ) : In j (x ^ k) := by
  unfold In; rw [map_pow]; exact pow_mem hx k
lemma in_one : In j 1 := by unfold In; rw [map_one]; exact one_mem _
lemma in_zero : In j 0 := by unfold In; rw [map_zero]; exact zero_mem _
lemma in_sum {ι : Type} (s : Finset ι) (f : ι → Qb) (h : ∀ i ∈ s, In j (f i)) : In j (∑ i ∈ s, f i) := by
  unfold In; rw [map_sum]; exact sum_mem h

lemma residueMap_embedding_add (hx : In j x) (hy : In j y) : rs p (j (x + y)) = rs p (j x) + rs p (j y) := by
  rw [residueMap_eq_residue_mk (hx.add hy), residueMap_eq_residue_mk hx, residueMap_eq_residue_mk hy, ← map_add]
  congr 1; exact Subtype.ext (map_add j x y)
lemma residueMap_embedding_mul (hx : In j x) (hy : In j y) : rs p (j (x * y)) = rs p (j x) * rs p (j y) := by
  rw [residueMap_eq_residue_mk (hx.mul hy), residueMap_eq_residue_mk hx, residueMap_eq_residue_mk hy, ← map_mul]
  congr 1; exact Subtype.ext (map_mul j x y)
lemma residueMap_embedding_neg (hx : In j x) : rs p (j (-x)) = - rs p (j x) := by
  rw [residueMap_eq_residue_mk hx.neg, residueMap_eq_residue_mk hx, ← map_neg]
  congr 1; exact Subtype.ext (map_neg j x)
lemma residueMap_embedding_one : rs p (j 1) = 1 := by
  rw [residueMap_eq_residue_mk in_one, ← map_one (IsLocalRing.residue (Ol p))]
  congr 1; exact Subtype.ext (map_one j)
lemma residueMap_embedding_zero : rs p (j 0) = 0 := by
  rw [residueMap_eq_residue_mk in_zero, ← map_zero (IsLocalRing.residue (Ol p))]
  congr 1; exact Subtype.ext (map_zero j)
lemma residueMap_embedding_pow (hx : In j x) (k : ℕ) : rs p (j (x ^ k)) = rs p (j x) ^ k := by
  induction k with
  | zero => simpa using (residueMap_embedding_one (j := j))
  | succ k ih => rw [pow_succ, residueMap_embedding_mul (hx.pow k) hx, ih, pow_succ]
lemma residueMap_embedding_sum {ι : Type} (s : Finset ι) (f : ι → Qb) (h : ∀ i ∈ s, In j (f i)) :
    rs p (j (∑ i ∈ s, f i)) = ∑ i ∈ s, rs p (j (f i)) := by
  induction s using Finset.induction_on with
  | empty => simpa using (residueMap_embedding_zero (j := j))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      residueMap_embedding_add (h a (Finset.mem_insert_self _ _)) (in_sum s f fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

lemma in_of_int (h : IsIntegral ℤ x) : In j x := HilbertGaloisRepresentation.HeckeMaximumPrinciple.mem_Ol_of_isIntegral (by
  have := h.map j.toIntAlgHom
  simpa using this)
lemma integral_coe_algebraicInteger (z : Zb) : In j ((z : Zb) : Qb) := in_of_int z.2
lemma teichmuller_eq_zero_or_root_of_unity (m : ℕ) (P : Ideal Zb) (a : Zb ⧸ P) :
    tch m P a = 0 ∨ ∃ z : Zb, z ^ m = 1 ∧ tch m P a = (z : Qb) := by
  unfold tch
  split_ifs with h
  · exact Or.inr ⟨h.choose, h.choose_spec.1, rfl⟩
  · exact Or.inl rfl
lemma coe_algebraicInteger_pow_eq_one {z : Zb} {m : ℕ} (h : z ^ m = 1) : ((z : Zb) : Qb) ^ m = 1 := by
  have := congrArg (algebraMap Zb Qb) h
  simpa using this
lemma integral_teichmuller (m : ℕ) (P : Ideal Zb) (a : Zb ⧸ P) : In j (tch m P a) := by
  rcases teichmuller_eq_zero_or_root_of_unity m P a with h | ⟨z, _, h⟩
  · rw [h]; exact in_zero
  · rw [h]; exact integral_coe_algebraicInteger z
attribute [local instance] Ideal.Quotient.field

end DworkFamily.M.TwistedCountIntegrality
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open scoped Classical

noncomputable section
namespace DworkFamily.M.TwistedCountIntegrality

lemma nat_notMem_of_mul {P : Ideal Zb} {a b : ℕ} (h : ((a * b : ℕ) : Zb) ∉ P) : (a : Zb) ∉ P := fun h' =>
  h (by rw [Nat.cast_mul]; exact Ideal.mul_mem_right _ _ h')

lemma fix_root {N : ℕ} {g : G} (hg : g ∈ Gal (AutomorphyLiftingStatement.cyc N)) {z : Qb} (hz : z ^ N = 1) : g z = z := by
  have : z ∈ AutomorphyLiftingStatement.cyc N := IntermediateField.subset_adjoin ℚ _ hz
  exact (IntermediateField.mem_fixingSubgroup_iff _ g).1 hg z this

section chr
attribute [local instance] Ideal.Quotient.field
variable {P : Ideal Zb} {m d e Q : ℕ}

lemma root_of_mem {x : Zb ⧸ P} (hP : P.IsMaximal) (hQ : 1 < Q) (hx : x ∈ FQx P Q) : x ^ (Q - 1) = 1 := by
  refine mul_left_cancel₀ hx.2 ?_
  rw [← pow_succ', Nat.sub_add_cancel hQ.le, mul_one]
  exact hx.1

lemma chr_lift (hs : Std m P Q) {x : Zb ⧸ P} (hx : x ∈ FQx P Q) :
    ∃ z : Zb, z ^ m = 1 ∧ Ideal.Quotient.mk P z = x ^ ((Q - 1) / m) ∧ chr m P Q x = (z : Qb) := by
  obtain ⟨hP, hm, hQ, hmod, -⟩ := hs
  have hd : m ∣ Q - 1 := (Nat.modEq_iff_dvd' hQ.le).1 hmod.symm
  have h1 : (x ^ ((Q - 1) / m)) ^ m = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel hd]; exact root_of_mem hP hQ hx
  obtain ⟨z, hz, hzx⟩ := FiniteSubfieldCharSum.lift P hm h1
  exact ⟨z, hz, hzx, by rw [chr, ← hzx, FiniteSubfieldCharSum.teichmuller_mk_eq P hm hz]⟩

lemma chr_pow_m (hs : Std m P Q) {x : Zb ⧸ P} (hx : x ∈ FQx P Q) : chr m P Q x ^ m = 1 := by
  obtain ⟨z, hz, -, h⟩ := chr_lift hs hx
  rw [h]; exact coe_algebraicInteger_pow_eq_one hz

lemma chr_div (hs : Std m P Q) (hde : m = d * e) (he : 0 < e) {x : Zb ⧸ P} (hx : x ∈ FQx P Q) :
    chr d P Q x = chr m P Q x ^ e := by
  obtain ⟨z, hz, hzx, h⟩ := chr_lift hs hx
  have hd0 : (d : Zb) ∉ P := nat_notMem_of_mul (hde ▸ hs.2.1)
  have hdv : m ∣ Q - 1 := (Nat.modEq_iff_dvd' hs.2.2.1.le).1 hs.2.2.2.1.symm
  obtain ⟨t, ht⟩ := hdv
  have hdpos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · exact absurd (by simp [h0]) hd0
    · exact h0
  have hmpos : 0 < m := by rw [hde]; positivity
  have e1 : (Q - 1) / d = (Q - 1) / m * e := by
    rw [ht, Nat.mul_div_cancel_left _ hmpos, hde, mul_assoc, Nat.mul_div_cancel_left _ hdpos, mul_comm]
  have hz2 : (z ^ e) ^ d = 1 := by
    rw [← pow_mul, mul_comm, ← hde, hz]
  rw [chr, e1, pow_mul, ← hzx, ← map_pow, FiniteSubfieldCharSum.teichmuller_mk_eq P hd0 hz2, h]
  simp

end chr

end DworkFamily.M.TwistedCountIntegrality
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open scoped Classical

noncomputable section
namespace DworkFamily.M.TwistedCountIntegrality
variable {p : ℕ} [Fact p.Prime]

def rU (p : ℕ) [Fact p.Prime] : (Ol p)ˣ →* (kl p)ˣ := Units.map (IsLocalRing.residue (Ol p)).toMonoidHom
def omU (p : ℕ) [Fact p.Prime] : G →* (kl p)ˣ := (rU p).comp (WeilDeligneTheory.A.integralCyclotomicCharacter₂ p)

lemma coe_modCyclotomicCharacterUnit (g : G) : ((omU p g : (kl p)ˣ) : kl p) = om p g := by
  show IsLocalRing.residue (Ol p) (WeilDeligneTheory.A.integralCyclotomicCharacter₂ p g : Ol p) = rs p (eps p g)
  rw [← WeilDeligneTheory.A.coe_integralCyclotomicCharacter, residueMap_coe_integers]

variable {M : Fld} {ψ ψ' : G → (kl p)ˣ} {w w' : ℕ}

variable {j : Qb →+* Ql p}

variable {m s : ℕ} {a : Fin s → ZMod m}

end DworkFamily.M.TwistedCountIntegrality
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open scoped Classical

noncomputable section
namespace DworkFamily.M.TwistedCountIntegrality
variable {p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p}

lemma modCyclotomicCharacter_eq_of_action {g : G} {a : ℕ} (h : ∀ z : Qb, z ^ p = 1 → g z = z ^ a) : ((omU p g : (kl p)ˣ) : kl p) = (a : kl p) := by
  have h1 : PadicInt.toZModPow 1 ((cyclotomicCharacter Qb p g.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) = (a : ZMod (p ^ 1)) := by
    rw [cyclotomicCharacter.toZModPow]
    symm
    refine modularCyclotomicCharacter.unique _ _ _ fun t ht => ?_
    have hz : (t : Qb) ^ p ^ 1 = 1 := by simpa using congrArg Units.val ((mem_rootsOfUnity _ _).1 ht)
    rw [ZMod.val_natCast, ← pow_eq_pow_mod _ hz]
    exact h t (by simpa using hz)
  have h2 : ((cyclotomicCharacter Qb p g.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) - (a : ℤ_[p]) ∈
      RingHom.ker (PadicInt.toZModPow 1 : ℤ_[p] →+* ZMod (p ^ 1)) := by
    rw [RingHom.mem_ker, map_sub, h1, map_natCast, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h2
  obtain ⟨t, ht⟩ := h2
  let y : Ol p := ⟨algebraMap ℚ_[p] (Ql p) (t : ℚ_[p]), mem_padicClosureIntegers_iff_norm_le_one₂.2 (by
    rw [norm_algebraMap']; exact PadicInt.norm_le_one _)⟩
  have e : (WeilDeligneTheory.A.integralCyclotomicCharacter₂ p g : Ol p) = (a : Ol p) + (p : Ol p) * y := by
    apply Subtype.ext
    rw [WeilDeligneTheory.A.coe_integralCyclotomicCharacter]
    have e1 : ((cyclotomicCharacter Qb p g.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) = a + p * t := by
      rw [pow_one] at ht
      rw [← ht]; ring
    unfold eps
    rw [e1]
    push_cast
    simp [y]
  show IsLocalRing.residue (Ol p) (WeilDeligneTheory.A.integralCyclotomicCharacter₂ p g : Ol p) = _
  have hp0 : (p : kl p) = 0 := by
    have := PolarisedDeformation.hf.char_kl (l := p)
    exact CharP.cast_eq_zero _ p
  rw [e, map_add, map_mul, map_natCast, map_natCast, hp0, zero_mul, add_zero]

end DworkFamily.M.TwistedCountIntegrality
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement Finset
open scoped Classical

set_option linter.unusedSectionVars false
noncomputable section
namespace DworkFamily.M.TwistedCountIntegrality
variable {N n u : ℕ}

def ZeroAndPowersFinset (N n u : ℕ) : Finset (ZMod N) := insert 0 ((range n).image fun i => (u : ZMod N) ^ i)

lemma label_eq_ite_zeroAndPowersFinset (k : ZMod N) : lab N n u k = if k ∈ ZeroAndPowersFinset N n u then 0 else k := by
  have : (k = 0 ∨ MemPowersMod N n u k) ↔ k ∈ ZeroAndPowersFinset N n u := by
    simp only [ZeroAndPowersFinset, mem_insert, mem_image, mem_range, MemPowersMod]
    exact or_congr Iff.rfl ⟨fun ⟨i, hi, e⟩ => ⟨i, hi, e.symm⟩, fun ⟨i, hi, e⟩ => ⟨i, hi, e.symm⟩⟩
  simp only [lab, this]

section
variable (h : Par N n u) [NeZero N]
include h

lemma nt : Nontrivial (ZMod N) := by
  have : Fact (1 < N) := ⟨by have := h.three; omega⟩
  infer_instance

lemma generator_pow_rank_eq_one : (u : ZMod N) ^ n = 1 := by
  rw [← h.ord]; exact pow_orderOf_eq_one _

lemma zero_notin : (0 : ZMod N) ∉ (range n).image fun i => (u : ZMod N) ^ i := by
  have := nt h
  intro h0
  obtain ⟨i, hi, e⟩ := mem_image.1 h0
  have hi' : i < n := mem_range.1 hi
  have h1 : (u : ZMod N) ^ n = 0 := by
    rw [show n = i + (n - i) by omega, pow_add, e, zero_mul]
  rw [generator_pow_rank_eq_one h] at h1
  exact one_ne_zero h1

lemma sum_A : ∑ k ∈ (range n).image (fun i => (u : ZMod N) ^ i), k = 0 := by
  have hinj : Set.InjOn (fun i => (u : ZMod N) ^ i) (range n : Set ℕ) := by
    intro a ha b hb e
    have h1 := pow_injOn_Iio_orderOf (x := (u : ZMod N))
    rw [h.ord] at h1
    exact h1 (by simpa using ha) (by simpa using hb) e
  rw [sum_image hinj]
  have h1 := mul_neg_geom_sum (u : ZMod N) n
  rw [generator_pow_rank_eq_one h, sub_self] at h1
  have hn1 : 1 < n := h.np.one_lt
  exact (h.unit 1 one_pos hn1).mul_right_eq_zero.1 (by simpa using h1)

lemma sum_all : ∑ k : ZMod N, k = 0 := by
  have h1 : ∑ k : ZMod N, k = - ∑ k : ZMod N, k := by
    rw [← sum_neg_distrib]
    exact (Equiv.sum_comp (Equiv.neg (ZMod N)) (fun k => k)).symm
  have h2 : (2 : ZMod N) * ∑ k : ZMod N, k = 0 := by
    rw [two_mul]; nth_rw 1 [h1]; simp
  have h3 : IsUnit (2 : ZMod N) := by
    have := (ZMod.isUnit_iff_coprime 2 N).2 (Nat.coprime_two_left.2 h.odd)
    simpa using this
  exact h3.mul_right_eq_zero.1 h2

lemma sum_label_eq_zero₂ : ∑ k : ZMod N, lab N n u k = 0 := by
  simp only [label_eq_ite_zeroAndPowersFinset]
  have h1 : ∑ k : ZMod N, (if k ∈ ZeroAndPowersFinset N n u then (0 : ZMod N) else k) =
      ∑ k : ZMod N, k - ∑ k ∈ ZeroAndPowersFinset N n u, k := by
    have e : ∀ k : ZMod N, (if k ∈ ZeroAndPowersFinset N n u then (0 : ZMod N) else k) = k - (if k ∈ ZeroAndPowersFinset N n u then k else 0) := by
      intro k; split_ifs <;> simp
    simp only [e]
    rw [sum_sub_distrib, sum_ite_mem, univ_inter]
  rw [h1, sum_all h, ZeroAndPowersFinset, sum_insert (zero_notin h), sum_A h]; simp

lemma fin_bij : Function.Bijective fun k : Fin N => ((k.val : ℕ) : ZMod N) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b e => Fin.ext ?_, by simp [ZMod.card]⟩
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
  rwa [Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at this

lemma sum_fin : ∑ k : Fin N, lab N n u ((k.val : ℕ) : ZMod N) = 0 := by
  rw [(fin_bij h).sum_comp (fun k => lab N n u k)]
  exact sum_label_eq_zero₂ h

end
end DworkFamily.M.TwistedCountIntegrality
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Finset
open scoped Classical

set_option linter.unusedSectionVars false
noncomputable section
namespace DworkFamily.M.TwistedCountIntegrality
attribute [local instance] Ideal.Quotient.field
variable {p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {N n u Q : ℕ} {P : Ideal Zb}

lemma in_chr (m : ℕ) (P : Ideal Zb) (Q : ℕ) (x : Zb ⧸ P) : In j (chr m P Q x) := integral_teichmuller _ _ _

end DworkFamily.M.TwistedCountIntegrality
end
end
