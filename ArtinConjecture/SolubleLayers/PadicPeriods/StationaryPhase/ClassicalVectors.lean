import ArtinConjecture.SolubleLayers.PadicPeriods.Residues.ResidueSum

open Filter Topology
open scoped Matrix

namespace ArtinSoluble.P.Cover
open Phase
variable {p : ℕ} [Fact p.Prime] {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C]
  {B : Boundary p C} {f : ℕ} {κ : Type} [Field κ] [Fintype κ] [CharP κ p] {L : Cover B f κ} {n : ℕ}
  {d : Type} [Fintype d] [DecidableEq d] {Φ Ψ : (d → WittVector p κ) → C}

theorem IsAnalytic.sum {ι : Type} (s : Finset ι) (c : ι → C) {Φ : ι → (d → WittVector p κ) → C}
    (h : ∀ i ∈ s, L.IsAnalytic n (Φ i)) : L.IsAnalytic n fun b => ∑ i ∈ s, c i * Φ i b := by
  have := B.complete; have := B.ultraC
  choose! Ψ H e using fun i hi => LubinTateResidues.exists_ana_comp_zz_of_isAnalytic (h i hi)
  simp +contextual only [e]
  exact (LubinTateResidues.Ana.sum s c H).isAnalytic

theorem IsAnalytic.indicator (hΦ : L.IsAnalytic n Φ) (S : Set (d → WittVector p κ)) (h : ℕ)
    (hS : ∀ b ∈ S, ∀ a : d → WittVector p κ, (∀ i, (p : WittVector p κ) ^ h ∣ a i) → b + a ∈ S) :
    L.IsAnalytic n (S.indicator Φ) := by
  have := B.complete; have := B.ultraC
  obtain ⟨Ψ, H, rfl⟩ := LubinTateResidues.exists_ana_comp_zz_of_isAnalytic hΦ
  obtain ⟨e, le, H⟩ := ((eventually_ge_atTop h).and H).exists
  choose A hA E using H
  refine ⟨S.indicator A, e, fun b => ?_⟩
  by_cases hb : b ∈ S
  · rw [Set.indicator_of_mem hb]
    refine ⟨hA b, fun a ha => ?_⟩
    rw [Set.indicator_of_mem (hS b hb a fun i => (pow_dvd_pow _ le).trans (ha i)), map_add]
    exact E b _ (LubinTateResidues.norm_zz_le_iff_dvd.2 ha)
  · rw [Set.indicator_of_notMem hb]
    refine ⟨LubinTateResidues.conv_zero, fun a ha => ?_⟩
    rw [LubinTateResidues.sumAt_zero, Set.indicator_of_notMem fun o => hb (by
      simpa using hS _ o (-a) fun i => ((pow_dvd_pow _ le).trans (ha i)).neg_right)]

theorem IsAnalytic.comp (hΦ : L.IsAnalytic n Φ) (g : Matrix d d (WittVector p κ)) (b : d → WittVector p κ) :
    L.IsAnalytic n fun x => Φ (g *ᵥ x + b) := by
  have := B.complete; have := B.ultraC
  obtain ⟨Ψ, H, rfl⟩ := LubinTateResidues.exists_ana_comp_zz_of_isAnalytic hΦ
  simpa only [map_add, LubinTateResidues.zz_mulVec_eq_blockEmbeddingMatrix_mulVec] using (H.comp g b).isAnalytic

variable (hp : 7 ≤ p)
include hp

end ArtinSoluble.P.Cover
