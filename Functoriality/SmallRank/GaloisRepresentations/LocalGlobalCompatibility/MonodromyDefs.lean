import Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Statement
import Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCompatibility.TrivialMonodromy
import Functoriality.SmallRank.LocalFields.WeilGroup.NilpotentExpLog
import Functoriality.SmallRank.GaloisRepresentations.LiftingRings.FontaineLaffailleStatements
import Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.UnipotentTensorKernel
import Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.PrimitiveTraces
import Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.GaloisSide
import Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Main
import Functoriality.SmallRank.GaloisRepresentations.RankOne.DeterminantNormalisations
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace AutomorphyLifting.MonodromyCompatibility
open AutomorphyLifting.E AutomorphyLifting.X
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
variable {l n : ℕ} [Fact l.Prime]
def parameterJordanType {x : WeilDeligneTheory.Pt} (φ : WeilDeligneTheory.Par x) : Multiset ℕ :=
  φ.bind fun a => Multiset.replicate ⌊(a.1.1.1 1).re⌋₊ (a.1.2 + 1)
def recT {K : Fld} [NumberField K] (π : Cusp K (Fin n)) (P : Ideal Zb) (hP : P.IsMaximal) : WeilDeligneTheory.Par (pt K P hP) :=
  AutomorphicRepresentationsGL.rec' (pt K P hP) _ ((π.loc (pt K P hP).v).tw ((1 - (n : ℂ)) / 2))
def localWeilDeligneParameter (K : Fld) [NumberField K] (P : Ideal Zb) (hP : P.IsMaximal) (ι : Ql l ≃+* ℂ) (r : Rep n (Ol l)) :
    WeilDeligneTheory.Par (pt K P hP) :=
  WeilDeligneTheory.wdPar (pt K P hP) ι fun g => (gen r g).val
def Dom {s : ℕ} (b : Fin s → ℕ) (lam : Multiset ℕ) : Prop :=
  ∀ I : Finset (Fin s), ∑ j ∈ I, b j ≤ (lam.map fun k => min k I.card).sum
def GaloisInertiaSatisfiesJordanTypeEquations (K : Fld) (P : Ideal Zb) {s : ℕ} (b : Fin s → ℕ) (r : Rep n (Ol l)) : Prop :=
  ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Ine P ⊓ Gal K ⊓ Gal N, TameTaylorWilesSystems.JordanTypeEquations b (fun _ => (1 : Ql l)) (gen r g).val
def GaloisJordanTypeDominance : Prop := ∀ (l n : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (r : Rep n (Ol l))
  (P : Ideal Zb) (hP : P.IsMaximal), (l : Zb) ∉ P → IsRep (Gal K) r →
  0 ∉ parameterJordanType (localWeilDeligneParameter K P hP ι r) ∧ (parameterJordanType (localWeilDeligneParameter K P hP ι r)).sum = n ∧
  ∀ (s : ℕ) (b : Fin s → ℕ), (∀ j, 0 < b j) → ∑ j, b j = n → (GaloisInertiaSatisfiesJordanTypeEquations K P b r ↔ Dom b (parameterJordanType (localWeilDeligneParameter K P hP ι r)))
end AutomorphyLifting.MonodromyCompatibility
end
end
section
open scoped Matrix Classical
open Finset Module
noncomputable section
namespace AutomorphyLifting.MonodromyCompatibility.JordanTypePartSums

theorem sum_range_ite_sub_succ_eq (d : ℕ → ℤ) (J m : ℕ) :
    ∑ j ∈ range m, (if J ≤ j then d j - d (j + 1) else 0) = d (min J m) - d m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    by_cases h : J ≤ m
    · rw [if_pos h, min_eq_left h, min_eq_left (by omega)]; ring
    · rw [if_neg h, min_eq_right (by omega), min_eq_right (by omega)]; ring

theorem comb (n : ℕ) (e d r : ℕ → ℕ) (he : ∀ j, e j + d (j + 1) = d j) (hd : ∀ j, d j + r (j + 1) = r j)
    (hn : r n = 0) (J : ℕ) : ∑ j ∈ range n, e j * min (j + 1) J + r J = r 0 := by
  have hr : ∀ j, n ≤ j → r j = 0 := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact hn
    | succ j _ ih => have := hd j; omega
  have hd0 : ∀ j, n ≤ j → d j = 0 := fun j hj => by have := hd j; have := hr j hj; omega
  have T : ∀ J, ∑ j ∈ range n, (if J ≤ j then e j else 0) = d J := by
    intro J
    have h1 := sum_range_ite_sub_succ_eq (fun j => (d j : ℤ)) J n
    have h2 : ∑ j ∈ range n, (if J ≤ j then (e j : ℤ) else 0) =
        ∑ j ∈ range n, (if J ≤ j then (d j : ℤ) - d (j + 1) else 0) :=
      sum_congr rfl fun j _ => by
        have := he j
        split_ifs
        · omega
        · rfl
    rw [h1] at h2
    have h3 : (d (min J n) : ℤ) - d n = d J := by
      rw [hd0 n le_rfl]
      by_cases h : J ≤ n
      · rw [min_eq_left h]; simp
      · rw [min_eq_right (by omega), hd0 J (by omega), hd0 n le_rfl]; simp
    have h4 := h2.trans h3
    exact_mod_cast h4
  induction J with
  | zero => simp
  | succ J ih =>
    have e1 : ∑ j ∈ range n, e j * min (j + 1) (J + 1) =
        ∑ j ∈ range n, e j * min (j + 1) J + ∑ j ∈ range n, (if J ≤ j then e j else 0) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      by_cases h : J ≤ j
      · rw [if_pos h, min_eq_right (by omega), min_eq_right (by omega)]; ring
      · rw [if_neg h, min_eq_left (by omega), min_eq_left (by omega)]; ring
    rw [e1, T J]
    have := hd J
    omega

theorem finrank_ker_inf_range_pow_add_finrank_range_pow_succ {E W : Type} [Field E] [AddCommGroup W] [Module E W] [FiniteDimensional E W]
    (f : Module.End E W) (j : ℕ) :
    finrank E (LinearMap.ker f ⊓ LinearMap.range (f ^ j) : Submodule E W) +
      finrank E (LinearMap.range (f ^ (j + 1))) = finrank E (LinearMap.range (f ^ j)) := by
  set p := LinearMap.range (f ^ j)
  let g : p →ₗ[E] W := f ∘ₗ p.subtype
  have h1 := LinearMap.finrank_range_add_finrank_ker g
  have h2 : LinearMap.range g = LinearMap.range (f ^ (j + 1)) := by
    rw [LinearMap.range_comp, Submodule.range_subtype, pow_succ', Module.End.mul_eq_comp,
      LinearMap.range_comp]
  have h3 : finrank E (LinearMap.ker g) = finrank E (LinearMap.ker f ⊓ p : Submodule E W) := by
    rw [← Submodule.finrank_map_subtype_eq p (LinearMap.ker g), LinearMap.ker_comp,
      Submodule.map_comap_subtype, inf_comm]
  rw [← h2, ← h3]; omega

theorem rank_map_eq {E E' : Type} [Field E] [Field E'] (ι : E →+* E') {a : ℕ}
    (M : Matrix (Fin a) (Fin a) E) : (M.map ι).rank = M.rank := by
  apply le_antisymm
  · have := TameTaylorWilesSystems.TameRingJordanTypes.rank_mono (RingHom.id E) ι (fun x hx => by
      rw [RingHom.mem_ker] at hx ⊢; simp [show x = 0 from hx]) M
    simpa using this
  · have := TameTaylorWilesSystems.TameRingJordanTypes.rank_mono ι (RingHom.id E) (fun x hx => by
      rw [RingHom.mem_ker] at hx ⊢; exact (map_eq_zero_iff ι ι.injective).1 hx) M
    simpa using this

theorem exp_rank {E : Type} [Field E] [CharZero E] {a : ℕ} {N : Matrix (Fin a) (Fin a) E}
    (hN : IsNilpotent N) (t : E) (j : ℕ) :
    ((IsNilpotent.exp (t • N) - 1) ^ j).rank ≤ (N ^ j).rank ∧
      (t ≠ 0 → ((IsNilpotent.exp (t • N) - 1) ^ j).rank = (N ^ j).rank) := by
  obtain ⟨Y, c, e⟩ := WeilDeligneTheory.exp_expand (hN.smul t)
  have cXY : Commute (t • N) Y := c _ (.refl _)
  have cXU : Commute (t • N) (1 + t • N * Y) :=
    (Commute.one_right _).add_right ((Commute.refl _).mul_right cXY)
  have hU : IsUnit (1 + t • N * Y) := (cXY.isNilpotent_mul_right (hN.smul t)).isUnit_one_add
  have e2 : (IsNilpotent.exp (t • N) - 1) ^ j = N ^ j * (t ^ j • (1 + t • N * Y) ^ j) := by
    rw [show IsNilpotent.exp (t • N) - 1 = t • N * (1 + t • N * Y) by rw [e]; noncomm_ring,
      cXU.mul_pow, smul_pow, Matrix.mul_smul, Matrix.smul_mul]
  rw [e2]
  refine ⟨Matrix.rank_mul_le_left _ _, fun ht => ?_⟩
  refine Matrix.rank_mul_eq_left_of_isUnit_det _ _ ?_
  rw [Matrix.det_smul]
  exact (isUnit_iff_ne_zero.2 (pow_ne_zero _ (pow_ne_zero j ht))).mul
    ((Matrix.isUnit_iff_isUnit_det _).1 (hU.pow j))

theorem exp_charpoly {E : Type} [Field E] [CharZero E] {a : ℕ} {N : Matrix (Fin a) (Fin a) E}
    (hN : IsNilpotent N) (t : E) :
    (IsNilpotent.exp (t • N)).charpoly = (Polynomial.X - Polynomial.C 1) ^ a :=
  PolarisedDeformation.mt1.charpoly_of_nil (IsNilpotent.isNilpotent_exp_sub_one (hN.smul t))

end AutomorphyLifting.MonodromyCompatibility.JordanTypePartSums
end
end
