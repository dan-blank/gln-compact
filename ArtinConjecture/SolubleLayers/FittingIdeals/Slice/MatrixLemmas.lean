import ArtinConjecture.SolubleLayers.SelmerGroups.Lines.MatrixLines
namespace ArtinSoluble.R.Nine
open Polynomial Matrix Module

variable {κ ν Λ : Type} [Field κ] [Fintype ν] [DecidableEq ν] [CommRing Λ]

theorem span_of_smul {M N G G' : Type} [AddCommGroup M] [Module κ M] [AddCommGroup N] [Module κ N] (e : M ≃ₗ[κ] N)
    {u : G → M} {v : G' → N} (h : Submodule.span κ (Set.range u) = ⊤)
    (H : ∀ g, ∃ g', ∃ c : κ, c ≠ 0 ∧ v g' = c • e (u g)) : Submodule.span κ (Set.range v) = ⊤ := by
  rw [eq_top_iff, ← e.range, ← Submodule.map_top, ← h, Submodule.map_span_le]
  rintro _ ⟨g, rfl⟩
  obtain ⟨g', c, hc, h⟩ := H g
  exact (Submodule.smul_mem_iff _ hc).mp (Submodule.subset_span ⟨g', h⟩)

theorem exists_line {M : Matrix ν ν κ} (hM : M.charpoly.Separable) {β c : κ} (hβ : M.charpoly.IsRoot β) (hc : β * c = 1) :
    ∃ ℓ, IsLineMat 1 (c • M) ℓ 0 0 := by
  let φ : End κ (ν → κ) := toLin' M
  let T : End κ (ν → κ) := φ - β • 1
  have hT : ∀ v, toLin' (c • M) v - v = c • T v := fun v => by simp [T, φ, smul_sub, smul_smul, mul_comm c, hc]
  have hc0 : c ≠ 0 := right_ne_zero_of_mul_eq_one hc
  have h1 : finrank κ (φ.maxGenEigenspace β) ≤ 1 := by
    rw [LinearMap.finrank_maxGenEigenspace_eq, charpoly_toLin']; exact rootMultiplicity_le_one_of_separable hM β
  have hle : LinearMap.ker T ≤ φ.maxGenEigenspace β := fun v hv => (End.mem_maxGenEigenspace _ _ _).mpr ⟨1, hv⟩
  have h2 : 1 ≤ finrank κ (LinearMap.ker T) := by
    rw [Submodule.one_le_finrank_iff, ← End.eigenspace_def]
    exact (End.hasEigenvalue_iff_isRoot_charpoly φ β).mpr (by rwa [charpoly_toLin'])
  have h3 := Submodule.finrank_mono hle
  have h4 := T.finrank_range_add_finrank_ker
  obtain ⟨l, hl0, hl⟩ := (LinearMap.range T).exists_le_ker_of_lt_top (Submodule.lt_top_of_finrank_lt_finrank (by omega))
  have h5 := Module.Dual.finrank_ker_add_one_of_ne_zero hl0
  have hr := Submodule.eq_of_le_of_finrank_le hl (by omega)
  have hk := Submodule.eq_of_le_of_finrank_le hle (by omega)
  obtain ⟨ℓ, rfl⟩ : ∃ ℓ : ν → κ, dotProductBilin κ κ ℓ = l := ⟨fun i => l (Pi.single i 1), by ext; simp⟩
  have hinj : ∀ v ∈ LinearMap.range T, T v = 0 → v = 0 := by
    rintro _ ⟨u, rfl⟩ e; exact hk.ge ((End.mem_maxGenEigenspace _ _ _).mpr ⟨2, e⟩)
  refine ⟨ℓ, isLineMat_iff.mpr ⟨LinearMap.surjective_of_ne_zero hl0, by simp, fun v => ?_, fun v hv e => ?_, fun v hv => ?_⟩⟩
  · rw [sub_zero, one_smul, ← sub_eq_zero, ← map_sub, hT, ← map_smul]; exact hl ⟨_, rfl⟩
  · rw [← sub_eq_zero, hT, smul_eq_zero_iff_right hc0] at e
    exact hinj v (hr.ge hv) e
  · obtain ⟨u, hu⟩ := LinearMap.surjective_of_injective (f := T.restrict (p := LinearMap.range T) fun x _ => ⟨x, rfl⟩)
      ((injective_iff_map_eq_zero _).mpr fun x hx => Subtype.ext (hinj x x.2 (congrArg Subtype.val hx))) ⟨v, hr.ge hv⟩
    exact ⟨β • u.1, hl (β • u).2, by rw [hT, map_smul, smul_smul, mul_comm, hc, one_smul]; exact congrArg Subtype.val hu⟩

end ArtinSoluble.R.Nine
