import Functoriality.SmallRank.PadicGroups.IntertwiningOperators.LeviProjection
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise NNReal
noncomputable section
namespace SymplecticTransfer.G4
open AdelicSymplecticBasics G1
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
variable {lam : Fin n → ℤ} {g h : Sp n (Fv F v)} {𝔣 : Fam n v} {l l' : 𝔣.Ch}
theorem residueCard_cpow_zpow (s : ℂ) (k : ℤ) : (((qv v : ℝ) : ℂ) ^ s) ^ k = ((qv v : ℝ) : ℂ) ^ (k * s) :=
  (Complex.cpow_int_mul _ _ _).symm
theorem q_cprod {ι : Type} (s : Finset ι) (f : ι → ℂ) :
    ∏ i ∈ s, ((qv v : ℝ) : ℂ) ^ f i = ((qv v : ℝ) : ℂ) ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => rw [Finset.prod_insert h, Finset.sum_insert h, ih, Complex.cpow_add _ _ LA.ofReal_residueCard_ne_zero]
theorem mono_eq {r : ℕ} (e : Fin r → ℤ) (z) : LA.mono v e z = ((qv v : ℝ) : ℂ) ^ ∑ i, e i * z i := by
  simp only [LA.mono, LocalFactorsTheory.powerPoint, residueCard_cpow_zpow, q_cprod]
variable (𝔣) in
def ch (z : 𝔣.Z) (g : Sp n (Fv F v)) : ℂ :=
  ∏ i, ((‖(g.val.submatrix (eB 𝔣 i) (eB 𝔣 i)).det‖ : ℝ) : ℂ) ^ z i
theorem isCh_ch_of_reg (hl : 𝔣.Reg l) (z) : IsCh (𝔣.up l) (ch 𝔣 z) := IsCh.prod _ fun i _ => (lev_blockEmbedding hl i).ch _
theorem ch_eq_prod_norm_det_bl_cpow (hl : 𝔣.Reg l) (hg : g ∈ parabolicSp v (𝔣.up l)) (z) :
    ch 𝔣 z g = ∏ i, ((‖(bl 𝔣 g i).val.det‖ : ℝ) : ℂ) ^ z i := by simp only [ch, leviBlock_val_eq_submatrix hl hg]
theorem blockCharacter_torusElement (z μ) : ch 𝔣 z (tt v μ) = ((qv v : ℝ) : ℂ) ^ (-∑ x, μ x * z (𝔣.β.blk x)) := by
  have : ∀ i, Function.Injective (eB 𝔣 i) := fun i a b h => Subtype.ext (Sum.inl_injective h)
  simp only [ch, det_tt (this _), residueCard_cpow_zpow, q_cprod]
  congr 1
  rw [← Finset.sum_fiberwise (s := Finset.univ) 𝔣.β.blk, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_subtype (p := fun a => 𝔣.β.blk a = i) _ (by simp)]
  push_cast
  rw [neg_mul, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by rw [a.2]; rfl
variable (𝔣) in
def ht (l : 𝔣.Ch) (z : 𝔣.Z) (g : Sp n (Fv F v)) : ℂ := ch 𝔣 z (iwasawa_decomposition_parabolicSp₂ (𝔣.up l) g).choose
end SymplecticTransfer.G4
