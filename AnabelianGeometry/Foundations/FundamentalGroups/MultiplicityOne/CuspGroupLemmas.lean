import Mathlib

noncomputable section
namespace PadicSections
namespace G
namespace PadicIntIsomorphism
open Filter Topology

variable {l : ℕ} [hl : Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G]

def IntegersInPadicInt (l : ℕ) [Fact l.Prime] : Set ℤ_[l] := Set.range (Int.cast : ℤ → ℤ_[l])

def intOf (x : IntegersInPadicInt l) : ℤ := Classical.choose x.2

theorem intOf_spec (x : IntegersInPadicInt l) : ((intOf x : ℤ) : ℤ_[l]) = x := Classical.choose_spec x.2

theorem intOf_eq (n : ℤ) : intOf (⟨(n : ℤ_[l]), n, rfl⟩ : IntegersInPadicInt l) = n :=
  Int.cast_injective (intOf_spec (⟨(n : ℤ_[l]), n, rfl⟩ : IntegersInPadicInt l))

theorem dvd_of_norm {m : ℤ} (a : ℕ) (h : ‖(m : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(a : ℤ))) : (l : ℤ) ^ a ∣ m :=
  PadicInt.norm_int_le_pow_iff_dvd.1 h

theorem auxiliary_map_property₂ (hpro : ∀ U : Set G, IsOpen U → (1 : G) ∈ U → ∃ N : Subgroup G, N.Normal ∧
      (N : Set G) ⊆ U ∧ ∃ a : ℕ, N.index = l ^ a) (g : G) :
    letI := IsTopologicalGroup.rightUniformSpace G
    UniformContinuous (fun x : IntegersInPadicInt l => g ^ intOf x) := by
  letI := IsTopologicalGroup.rightUniformSpace G
  rw [UniformContinuous, uniformity_eq_comap_nhds_one', tendsto_comap_iff]
  rw [(nhds_basis_opens (1 : G)).tendsto_right_iff]
  rintro U ⟨h1U, hUo⟩
  obtain ⟨N, hNn, hNU, a, ha⟩ := hpro U hUo h1U
  have hpos : (0 : ℝ) < (l : ℝ) ^ (-(a : ℤ)) := zpow_pos (by exact_mod_cast hl.out.pos) _
  filter_upwards [Metric.dist_mem_uniformity hpos] with p hp
  apply hNU
  simp only [Function.comp_apply]
  have hd : (l : ℤ) ^ a ∣ intOf p.2 - intOf p.1 := by
    apply dvd_of_norm a
    have : ((intOf p.2 - intOf p.1 : ℤ) : ℤ_[l]) = (p.2 : ℤ_[l]) - p.1 := by
      push_cast [intOf_spec]; rfl
    rw [this]
    have hd' : dist p.1 p.2 < (l : ℝ) ^ (-(a : ℤ)) := hp
    rw [Subtype.dist_eq, dist_eq_norm] at hd'
    rw [norm_sub_rev]; exact hd'.le
  obtain ⟨m, hm⟩ := hd
  have hgN : g ^ (l ^ a) ∈ N := by
    have := Subgroup.pow_index_mem N g
    rwa [ha] at this
  have : g ^ intOf p.2 * (g ^ intOf p.1)⁻¹ = (g ^ (l ^ a)) ^ m := by
    rw [← zpow_neg, ← zpow_add, ← sub_eq_add_neg, hm, zpow_mul]
    norm_cast
  rw [this]
  exact N.zpow_mem hgN m

theorem denseRange_integersInPadicInt_val : DenseRange (Subtype.val : IntegersInPadicInt l → ℤ_[l]) := by
  rw [DenseRange, Subtype.range_coe_subtype]
  exact PadicInt.denseRange_intCast

variable (hpro : ∀ U : Set G, IsOpen U → (1 : G) ∈ U → ∃ N : Subgroup G, N.Normal ∧
      (N : Set G) ⊆ U ∧ ∃ a : ℕ, N.index = l ^ a) (g : G)
include hpro

def psi : ℤ_[l] → G :=
  letI := IsTopologicalGroup.rightUniformSpace G
  (isUniformEmbedding_subtype_val.isUniformInducing.isDenseInducing (denseRange_integersInPadicInt_val (l := l))).extend
    (fun x : IntegersInPadicInt l => g ^ intOf x)

omit hpro in
theorem psi_def : psi (l := l) g = (letI := IsTopologicalGroup.rightUniformSpace G
  (isUniformEmbedding_subtype_val.isUniformInducing.isDenseInducing (denseRange_integersInPadicInt_val (l := l))).extend
    (fun x : IntegersInPadicInt l => g ^ intOf x)) := rfl

theorem psi_cont : Continuous (psi (l := l) g) := by
  letI := IsTopologicalGroup.rightUniformSpace G
  rw [psi_def]
  exact (uniformContinuous_uniformly_extend isUniformEmbedding_subtype_val.isUniformInducing
    denseRange_integersInPadicInt_val (auxiliary_map_property₂ hpro g)).continuous

theorem psi_int (n : ℤ) : psi (l := l) g (n : ℤ_[l]) = g ^ n := by
  letI := IsTopologicalGroup.rightUniformSpace G
  rw [psi_def]
  have := uniformly_extend_of_ind isUniformEmbedding_subtype_val.isUniformInducing
    denseRange_integersInPadicInt_val (auxiliary_map_property₂ hpro g) (⟨(n : ℤ_[l]), n, rfl⟩ : IntegersInPadicInt l)
  rw [this, intOf_eq]

theorem psi_add (s t : ℤ_[l]) : psi (l := l) g (s + t) = psi g s * psi g t := by
  refine DenseRange.induction_on₂ PadicInt.denseRange_intCast ?_ (fun a b => ?_) s t
  · exact isClosed_eq ((psi_cont hpro g).comp continuous_add)
      (((psi_cont hpro g).comp continuous_fst).mul ((psi_cont hpro g).comp continuous_snd))
  · rw [← Int.cast_add, psi_int hpro, psi_int hpro, psi_int hpro, zpow_add]

end PadicIntIsomorphism
end G
end PadicSections
