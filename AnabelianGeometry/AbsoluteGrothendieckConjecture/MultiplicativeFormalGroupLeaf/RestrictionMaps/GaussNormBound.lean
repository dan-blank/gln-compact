import AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.RestrictionMaps.TateAlgebraImage

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key

noncomputable section

section Sum

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] {r : ℝ}

theorem sum_mem_tateAlgebra_and_gaussNorm_le₂ (hr : 0 ≤ r) {ι : Type*} (s : Finset ι)
    (g : ι → MvPowerSeries (Fin 1) K) (hg : ∀ i ∈ s, g i ∈ tateAlgebraEqualRadius K 1 r) {M : ℝ}
    (hM : 0 ≤ M) (hgM : ∀ i ∈ s, polyradiusGaussNorm (fun _ : Fin 1 => r) (g i) ≤ M) :
    (∑ i ∈ s, g i) ∈ tateAlgebraEqualRadius K 1 r ∧ polyradiusGaussNorm (fun _ : Fin 1 => r) (∑ i ∈ s, g i) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, ?_⟩
    rw [Finset.sum_empty]
    unfold polyradiusGaussNorm
    rw [MvPowerSeries.gaussNorm_zero _ _ norm_zero]
    exact hM
  | insert i s hi ih =>
    obtain ⟨h1, h2⟩ := ih (fun j hj => hg j (Finset.mem_insert_of_mem hj))
      (fun j hj => hgM j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi]
    have hgi := hg i (Finset.mem_insert_self i s)
    refine ⟨add_mem hgi h1, ?_⟩
    exact (oneVarGaussNorm_add_le_max hr hgi h1).trans
      (max_le (hgM i (Finset.mem_insert_self i s)) h2)

end Sum

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (P : discreteValuedGaloisData p Cp G)

theorem rankOneBase_exists_representative_lat (n : ℕ) (x : (rankOneBase P).Ainf) (hx : x ∈ (rankOneBase P).A n ⊤) :
    ∃ y : AddMonoidAlgebra (rankOneBase P).PS (padicRationalSpace p (rankOneBase P).h),
      (∀ a, y.coeff a ∈ (rankOneBase P).PolydiscTateAlgebra ⊤) ∧ (∀ a ∈ y.coeff.support, a ∈ (rankOneBase P).lat n) ∧
      Ideal.Quotient.mk _ y = x := by
  classical
  induction hx using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨a, ha, f, hf, rfl⟩ := hx
    refine ⟨AddMonoidAlgebra.single a f, fun b => ?_, fun b hb => ?_, rfl⟩
    · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs
      · exact hf
      · exact zero_mem _
    · rw [AddMonoidAlgebra.coeff_single] at hb
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hb)]
      exact ha
  | zero =>
    exact ⟨0, fun a => by rw [AddMonoidAlgebra.coeff_zero]; exact zero_mem _,
      fun a ha => by simp at ha, map_zero _⟩
  | one =>
    refine ⟨1, fun b => ?_, fun b hb => ?_, map_one _⟩
    · rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single] at hb
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hb)]
      exact zero_mem _
  | add x y _ _ hx hy =>
    obtain ⟨y1, h1, s1, rfl⟩ := hx
    obtain ⟨y2, h2, s2, rfl⟩ := hy
    refine ⟨y1 + y2, fun a => ?_, fun a ha => ?_, map_add _ _ _⟩
    · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      exact add_mem (h1 a) (h2 a)
    · rw [AddMonoidAlgebra.coeff_add] at ha
      rcases Finset.mem_union.mp (Finsupp.support_add ha) with h | h
      · exact s1 a h
      · exact s2 a h
  | neg x _ hx =>
    obtain ⟨y1, h1, s1, rfl⟩ := hx
    refine ⟨-y1, fun a => ?_, fun a ha => ?_, map_neg _ _⟩
    · rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]
      exact neg_mem (h1 a)
    · rw [AddMonoidAlgebra.coeff_neg, Finsupp.support_neg] at ha
      exact s1 a ha
  | mul x y _ _ hx hy =>
    obtain ⟨y1, h1, s1, rfl⟩ := hx
    obtain ⟨y2, h2, s2, rfl⟩ := hy
    refine ⟨y1 * y2, fun c => ?_, fun c hc => ?_, map_mul _ _ _⟩
    · rw [AddMonoidAlgebra.coeff_mul]
      refine sum_mem fun a _ => sum_mem fun b _ => ?_
      beta_reduce
      split_ifs
      · exact mul_mem (h1 a) (h2 b)
      · exact zero_mem _
    · by_contra hcn
      apply Finsupp.mem_support_iff.mp hc
      rw [AddMonoidAlgebra.coeff_mul]
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
      beta_reduce
      rw [if_neg]
      rintro rfl
      exact hcn (add_mem (s1 a ha) (s2 b hb))

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps
