import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace ProcyclicPadicCharacters

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {l : ℕ} [Fact l.Prime]

def characterModPow (ψ : G →* Multiplicative ℤ_[l]) (m : ℕ) : G →* Multiplicative (ZMod (l ^ m)) :=
  (AddMonoidHom.toMultiplicative
    ((PadicInt.toZModPow m : ℤ_[l] →+* ZMod (l ^ m)) : ℤ_[l] →+ ZMod (l ^ m))).comp ψ

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem characterModPow_apply (ψ : G →* Multiplicative ℤ_[l]) (m : ℕ) (g : G) :
    Multiplicative.toAdd (characterModPow ψ m g) = PadicInt.toZModPow m (Multiplicative.toAdd (ψ g)) := rfl

omit [Fact l.Prime] in
theorem coset {N : Subgroup G} (hN : IsOpen (N : Set G)) {si σ : G}
    (hσ : σ ∈ (Subgroup.zpowers si).topologicalClosure) : ∃ i : ℤ, (si ^ i)⁻¹ * σ ∈ N := by
  have hU : IsOpen {x : G | x⁻¹ * σ ∈ N} :=
    hN.preimage ((continuous_inv).mul continuous_const)
  have hσU : σ ∈ {x : G | x⁻¹ * σ ∈ N} := by simp [N.one_mem]
  have hσ' : σ ∈ closure (Subgroup.zpowers si : Set G) := by
    rw [← Subgroup.topologicalClosure_coe]; exact hσ
  obtain ⟨x, hxU, hxz⟩ := mem_closure_iff.1 hσ' _ hU hσU
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hxz
  exact ⟨i, hxU⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem val_coset (ψ : G →* Multiplicative ℤ_[l]) (m : ℕ) {si σ : G} (i : ℤ)
    (h : (si ^ i)⁻¹ * σ ∈ (characterModPow ψ m).ker) :
    PadicInt.toZModPow m (Multiplicative.toAdd (ψ σ)) =
      (i : ZMod (l ^ m)) * PadicInt.toZModPow m (Multiplicative.toAdd (ψ si)) := by
  rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at h
  rw [← characterModPow_apply, ← h, characterModPow_apply, map_zpow, toAdd_zpow, map_zsmul, zsmul_eq_mul]

theorem inj (ψ : G →* Multiplicative ℤ_[l]) (hψ : ∀ m, IsOpen ((characterModPow ψ m).ker : Set G)) {si : G}
    (hu : IsUnit (Multiplicative.toAdd (ψ si)))
    (hsep : ∀ g : G, g ≠ 1 → ∃ N : Subgroup G, IsOpen (N : Set G) ∧ g ∉ N ∧
      ∃ a : ℕ, si ^ (l ^ a) ∈ N)
    {σ : G} (hσ : σ ∈ (Subgroup.zpowers si).topologicalClosure)
    (h0 : Multiplicative.toAdd (ψ σ) = 0) : σ = 1 := by
  by_contra hne
  obtain ⟨N, hN, hσN, a, ha⟩ := hsep σ hne
  obtain ⟨i, hi⟩ := coset (N := N ⊓ (characterModPow ψ a).ker) (by rw [Subgroup.coe_inf]; exact hN.inter (hψ a)) hσ
  have hv := val_coset ψ a i hi.2
  rw [h0, map_zero] at hv
  have hua : IsUnit (PadicInt.toZModPow a (Multiplicative.toAdd (ψ si))) := hu.map _
  have hi0 : (i : ZMod (l ^ a)) = 0 := by
    rcases hua with ⟨u, hu'⟩
    have := hv.symm
    rw [← hu'] at this
    simpa using congrArg (· * ((u⁻¹ : (ZMod (l ^ a))ˣ) : ZMod (l ^ a))) this
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hi0
  obtain ⟨q, hq⟩ := hi0
  have hsi : si ^ i ∈ N := by
    rw [hq, zpow_mul]
    exact N.zpow_mem (by exact_mod_cast ha) q
  apply hσN
  have : σ = si ^ i * ((si ^ i)⁻¹ * σ) := by group
  rw [this]
  exact N.mul_mem hsi hi.1

theorem rel (ψ ψ' : G →* Multiplicative ℤ_[l]) (hψ : ∀ m, IsOpen ((characterModPow ψ m).ker : Set G))
    (hψ' : ∀ m, IsOpen ((characterModPow ψ' m).ker : Set G)) {si σ : G}
    (hσ : σ ∈ (Subgroup.zpowers si).topologicalClosure) :
    Multiplicative.toAdd (ψ σ) * Multiplicative.toAdd (ψ' si) =
      Multiplicative.toAdd (ψ' σ) * Multiplicative.toAdd (ψ si) := by
  apply PadicInt.ext_of_toZModPow.mp
  intro m
  obtain ⟨i, hi⟩ := coset (N := (characterModPow ψ m).ker ⊓ (characterModPow ψ' m).ker) (by rw [Subgroup.coe_inf]; exact (hψ m).inter (hψ' m)) hσ
  rw [map_mul, map_mul, val_coset ψ m i hi.1, val_coset ψ' m i hi.2]
  ring

end ProcyclicPadicCharacters
end G
end PadicSections
