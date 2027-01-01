import GaussianModel.MaassForms.Reduction.ValuationRanks.Category
import GaussianModel.MaassForms.Reduction.ValuationRanks.Scales
import GaussianModel.MaassForms.RichFields.UltralimitMaps
import GaussianModel.MaassForms.RemoteFields.Depth.Basic

namespace Maass.Reduction.ValuationRanks.Valuations
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Filter Topology
open GaussianFoundations.Places (val)
noncomputable section

theorem IsEnd.tendsto {l} (h : IsEnd l) {f : ℝ → ℝ} (m : Monotone f) {a b} (k : ∀ s, f s ∈ Set.Icc a b) : Tendsto f l (𝓝 (limUnder l f)) := by
  obtain rfl | rfl := h
  exacts [tendsto_nhds_limUnder ⟨_, m.tendsto_nhdsGT 0⟩, tendsto_nhds_limUnder ⟨_, tendsto_atTop_ciSup m ⟨b, Set.forall_mem_range.2 fun s => (k s).2⟩⟩]

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {l : Filter ℝ} {𝒰 : Ultrafilter ℕ}

variable (L) in
structure Depths where
  v : ℕ → L.Place
  ϖ (n : ℕ) : Powers (v n)
  Δ : ℕ → ℝ
  pos (n : ℕ) : 0 < Δ n

variable [HasCopies L]

omit [Sheaves L] [Places L] in
theorem exists_terms (a : (FieldUltrapower 𝒰 L).Map ι κ) : ∃ b : ℕ → L.Map ι κ, ultralimitMap 𝒰 b = a := by
  obtain ⟨X, _, e⟩ := exists_ultralimit_eq a.graph
  obtain ⟨b, _, -, h⟩ := exists_ultralimitMap (φ := a) (fun _ => rich_top) (e ▸ SubField.uprod_ultralimit (by simp))
  exact ⟨b, h⟩

omit [Sheaves L] [Places L] [HasCopies L] in
theorem ultralimitMap_sub (a b : ℕ → L.Map ι κ) : ultralimitMap 𝒰 (fun n => a n - b n) = ultralimitMap 𝒰 a - ultralimitMap 𝒰 b := by
  have e {K : Lin} (a b : K.Map ι κ) : a - b = (Lin.Map.ofMat (.fst - .snd)).comp ((a.prod b).comp (.ofMat (.pair 1 1))) := by ext; simp
  have : ultralimitMap 𝒰 (fun n => (a n).prod (b n)) = (ultralimitMap 𝒰 a).prod (ultralimitMap 𝒰 b) := Lin.Map.graph_injective (by rw [← ultralimit_graph]; simp [Lin.Map.graph_prod])
  simp [e, this]

namespace Depths
variable (D : Depths L) (η θ : ℝ) (a a' : (FieldUltrapower 𝒰 L).Map ι κ) (b : (FieldUltrapower 𝒰 L).Map κ μ)

def ρ : ℝ := limUnder 𝒰 fun n => (D.ϖ n).r (η * D.Δ n) ((exists_terms a).choose n)

variable (𝒰) in
theorem tendsto_r (a : ℕ → L.Map ι κ) : Tendsto (fun n => (D.ϖ n).r (η * D.Δ n) (a n)) 𝒰 (𝓝 (D.ρ η (ultralimitMap 𝒰 a))) := by
  have e := (exists_terms (ultralimitMap 𝒰 a)).choose_spec
  refine (Remote.tendsto_limUnder_of_mem fun n => ⟨Powers.r_nonneg .., Powers.r_le_card ..⟩).congr_dist ?_
  generalize (exists_terms (ultralimitMap 𝒰 a)).choose = b at e
  have (a b : ℕ → L.Map ι κ) (e : ultralimitMap 𝒰 a = ultralimitMap 𝒰 b) : Tendsto (fun n => rk (a n - b n).range) 𝒰 (𝓝 0) := by
    simpa [ultralimitMap_sub, e] using tendsto_rk_ultralimit 𝒰 fun n => (a n - b n).range
  refine squeeze_zero (by simp) (fun n => abs_sub_le_iff.2 ?_) (add_zero (0 : ℝ) ▸ (this a b e.symm).add (this b a e))
  constructor <;> linarith [(D.ϖ n).r_le_add_rk (η * D.Δ n) (a n) (b n), (D.ϖ n).r_le_add_rk (η * D.Δ n) (b n) (a n), rk_nonneg (a n - b n).range, rk_nonneg (b n - a n).range]

@[simp] theorem ρ_perm (g) : D.ρ η ((perm g).onMap a) = D.ρ η a := by
  obtain ⟨a, rfl⟩ := exists_terms a
  rw [show (perm g).onMap (ultralimitMap 𝒰 a) = ultralimitMap 𝒰 fun n => (perm g).onMap (a n) from Lin.Map.graph_injective (by
    simp only [← ultralimit_graph, ← Hom.map_graph, ultralimit_perm])]
  exact tendsto_nhds_unique (D.tendsto_r ..) (by simpa using D.tendsto_r 𝒰 η a)

variable (e : IsEnd l)
include e

omit e

variable {D} {k : Lin} [Tensor k] {x : Galois.Point (FieldUltrapower 𝒰 L) k}

end Depths

end
end Maass.Reduction.ValuationRanks.Valuations
