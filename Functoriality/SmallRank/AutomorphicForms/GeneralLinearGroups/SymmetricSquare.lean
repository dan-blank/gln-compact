import Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.RankinSelberg
import Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.SymmetricSquareIsobaric
import Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.Parameters
open NumberField Matrix Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData WeilDeligneTheory EulerProductAnalysis AutomorphicComparison Lc
namespace Lt
variable {K : TotallyRealSubfield} {n : ℕ}
theorem tr_le {M : Multiset ℂ} {B : ℝ} (h : ∀ α ∈ M, ‖α‖ ≤ B) (k : ℕ) : ‖DirichletSeriesPositivity.trPow M k‖ ≤ M.card * B ^ k := by
  induction M using Multiset.induction_on with
  | empty => simp [DirichletSeriesPositivity.trPow]
  | cons a M ih =>
    have := ih fun α hα => h α (Multiset.mem_cons_of_mem hα)
    have a1 := pow_le_pow_left₀ (norm_nonneg _) (h a (Multiset.mem_cons_self _ _)) k
    simp only [DirichletSeriesPositivity.trPow, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons] at *
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow]; push_cast; linarith
theorem symAt {S : Finset (SymmetricPowerDeduction.Pl K)} {α : TotallyRealFieldFinitePlace K → Fin n → ℂ}
    (hb : ∀ v, Sum.inl v ∉ S → ∀ a, ‖α v a‖ ≤ (qv v : ℝ) ^ (1 / 2 : ℝ)) {s : ℂ} (hs : 2 < s.re) :
    Summable (term (fun v => symSquareTraceCoeff (ms (α v))) S s) ∧ SymAt S α s (EulerProductFunction (fun v => symSquareTraceCoeff (ms (α v))) S s) := by
  have q2 : ∀ v : TotallyRealFieldFinitePlace K, (2 : ℝ) ≤ qv v := fun v => by exact_mod_cast two_le_qv₂ v
  have b : ∀ v, Sum.inl v ∉ S → ∀ x ∈ projectionDatum (α v), ‖x‖ ≤ qv v := fun v hv x hx => by
    obtain ⟨p, -, rfl⟩ := Multiset.mem_map.1 hx
    rw [norm_mul]
    refine (mul_le_mul (hb v hv _) (hb v hv _) (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [← Real.rpow_add (by linarith [q2 v])]; norm_num
  have sm := (eul_diff (c := fun v => symSquareTraceCoeff (ms (α v))) (S := S) (b := 1) (s := s)
    (n := (Finset.univ.sigma fun i : Fin n => Finset.Ici i).card) (fun v hv k => by
      rw [← trPow_prs_eq_csym, mul_one, Real.rpow_natCast]
      simpa [projectionDatum] using tr_le (b v hv) k) (by linarith)).1
  refine ⟨sm, ?_⟩
  have key : ∀ v : Out S, ∃ g, HasSum (fun k : ℕ => term (fun v => symSquareTraceCoeff (ms (α v))) S s (v, k)) g ∧
      Complex.exp g = (SymplecticTransfer.iSym (α v.1) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹ := fun v => by
    obtain ⟨g, h1, h2⟩ := log_exists_hasSum_tracePow_exp_eq_inv_prod (projectionDatum (α v.1)) ((qv v.1 : ℂ) ^ (-s)) fun x hx => norm_lt ((b _ v.2 x hx).trans_lt (by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (x := qv v.1) (y := 1) (z := s.re) (by linarith [q2 v.1]) (by linarith)))
    refine ⟨g, ?_, h2.trans (by rw [prod_one_sub_prs_eq_iSym]; simp [SymplecticTransfer.qv, qv])⟩
    convert h1 using 2 with k
    simp only [term, trPow_prs_eq_csym]
    rw [← Complex.cpow_nat_mul]; push_cast; congr 3; ring
  choose g h1 h2 using key
  have := (sm.hasSum.prod_fiberwise h1).cexp
  unfold SymAt EulerProductFunction
  convert this using 1
  ext v; exact (h2 v).symm
end Lt
open Lt
end AutomorphicRepresentationsGL
