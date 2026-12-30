import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.Part01
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.Existence

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.LegendreLatticeField

open Polynomial WeierstrassCurve.Affine IsogenyEstimate.TranscendenceArgument.U

noncomputable section

def divPair (L : PeriodPair) (N : ℕ) (hN : 0 < N) : PeriodPair where
  ω₁ := L.ω₁ / N
  ω₂ := L.ω₂ / N
  indep := by
    have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    refine LinearIndependent.pair_iff.mpr fun s t hst => ?_
    refine LinearIndependent.pair_iff.mp L.indep s t ?_
    rw [Complex.real_smul, Complex.real_smul] at hst ⊢
    have h2 := congrArg (· * (N : ℂ)) hst
    simp only [zero_mul, add_mul] at h2
    rw [← h2]
    field_simp

theorem latOver (L : PeriodPair) (w : ℂ) (N : ℕ) (hN : 0 < N) (hw : (N : ℂ) * w ∈ L.lattice) :
    ∃ L' : PeriodPair, ∀ z : ℂ, z ∈ L'.lattice ↔ ∃ k : ℤ, z - k * w ∈ L.lattice := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  set S : Submodule ℤ ℂ := L.lattice ⊔ Submodule.span ℤ {w} with hSdef
  have hmemS : ∀ z, z ∈ S ↔ ∃ k : ℤ, z - k * w ∈ L.lattice := by
    intro z
    rw [Submodule.mem_sup]
    constructor
    · rintro ⟨y, hy, v, hv, rfl⟩
      obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hv
      exact ⟨k, by simpa [zsmul_eq_mul] using hy⟩
    · rintro ⟨k, hk⟩
      exact ⟨z - k * w, hk, k * w, Submodule.mem_span_singleton.mpr ⟨k, by simp [zsmul_eq_mul]⟩,
        by ring⟩
  set LN := divPair L N hN
  have hLS : L.lattice ≤ S := le_sup_left
  have hSLN : S ≤ LN.lattice := by
    apply sup_le
    · intro z hz
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
      refine PeriodPair.mem_lattice.mpr ⟨m * N, n * N, ?_⟩
      simp only [LN, divPair]
      push_cast
      field_simp
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      obtain ⟨m, n, h⟩ := PeriodPair.mem_lattice.mp hw
      refine PeriodPair.mem_lattice.mpr ⟨m, n, ?_⟩
      simp only [LN, divPair]
      field_simp
      linear_combination h
  let bb := Submodule.basisOfPidOfLE hSLN LN.latticeBasis
  have hfS : Module.finrank ℤ S = bb.1 := by
    rw [Module.finrank_eq_card_basis bb.2, Fintype.card_fin]
  have : Module.Finite ℤ S := Module.Finite.of_basis bb.2
  have hle2 : Module.finrank ℤ S ≤ 2 := by
    have := Submodule.finrank_mono hSLN
    rwa [PeriodPair.finrank_lattice] at this
  have hge2 : 2 ≤ Module.finrank ℤ S := by
    have := Submodule.finrank_mono hLS
    rwa [PeriodPair.finrank_lattice] at this
  have hn2 : bb.1 = 2 := by omega
  let b2 : Module.Basis (Fin 2) ℤ S := bb.2.reindex (finCongr hn2)
  have hsum : ∀ s : S, (s : ℂ) = ((b2.repr s 0 : ℤ) : ℂ) * (b2 0 : ℂ) + ((b2.repr s 1 : ℤ) : ℂ) * (b2 1 : ℂ) := by
    intro s
    have e := b2.sum_repr s
    rw [Fin.sum_univ_two] at e
    have e2 := congrArg (fun x : S => (x : ℂ)) e
    simp only [Submodule.coe_add, Submodule.coe_smul, zsmul_eq_mul] at e2
    exact e2.symm
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range ![(b2 0 : ℂ), (b2 1 : ℂ)]) := by
    have key : ∀ s ∈ S, s ∈ Submodule.span ℝ (Set.range ![(b2 0 : ℂ), (b2 1 : ℂ)]) := by
      intro s hs
      rw [show s = _ from hsum ⟨s, hs⟩]
      refine add_mem ?_ ?_
      · rw [← Complex.ofReal_intCast, ← Complex.real_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp⟩)
      · rw [← Complex.ofReal_intCast, ← Complex.real_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by simp⟩)
    intro z _
    rw [← L.basis.sum_repr z, Fin.sum_univ_two]
    refine add_mem (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
    · rw [PeriodPair.basis_zero]; exact key _ (hLS L.ω₁_mem_lattice)
    · rw [PeriodPair.basis_one]; exact key _ (hLS L.ω₂_mem_lattice)
  have hind : LinearIndependent ℝ ![(b2 0 : ℂ), (b2 1 : ℂ)] :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan (by simp)
  refine ⟨⟨(b2 0 : ℂ), (b2 1 : ℂ), hind⟩, fun z => ?_⟩
  rw [← hmemS]
  constructor
  · intro hz
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
    rw [← zsmul_eq_mul, ← zsmul_eq_mul]
    exact add_mem (S.smul_mem m (b2 0).2) (S.smul_mem n (b2 1).2)
  · intro hz
    refine PeriodPair.mem_lattice.mpr ⟨b2.repr ⟨z, hz⟩ 0, b2.repr ⟨z, hz⟩ 1, ?_⟩
    exact (hsum ⟨z, hz⟩).symm


end

end IsogenyEstimate.TranscendenceArgument.LegendreLatticeField
