import GaussianModel.MaassForms.Variety.Classes
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import GaussianModel.MaassForms.RichFields.UltraproductSubfields
import GaussianModel.RankTwo.Foundations.SampledSystems.Embedding
import GaussianModel.RankTwo.Foundations.Weights.RieszExtension
import GaussianModel.MaassForms.Subsystems.Compactness.Subsystems
import GaussianModel.MaassForms.Classes.HallLemma

noncomputable section
namespace RankTwoForms.Hybrid.MultiSurfaceFunctions
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {k k' : Lin} [Tensor k] [Tensor k'] {I ι κ : Type} {𝒰 : Ultrafilter I} [Finite ι] [Finite κ] {R : Set Site} {ε δ δ' Λ : ℝ}

structure Flat (ε : ℝ) (A : (FieldUltrapower 𝒰 k).Sub Unit) : Prop where
  pos : rk A < 1
  le (K : k.Sub Unit) : (1 - rk A) * (rk K - ε) ≤ exc (udiag 𝒰 k K) A

structure Presents (ε : ℝ) (A : (FieldUltrapower 𝒰 k).Sub Unit) (C : k.Sub ι) (Y : (FieldUltrapower 𝒰 k).Sub ι) : Prop where
  excessDiagonalLe₂ : exc (udiag 𝒰 k C) (A.pow ι ⊔ Y) ≤ (1 - rk A) * ε
  rk_le : rk Y ≤ rk C + ε

theorem Flat.mono {A : (FieldUltrapower 𝒰 k).Sub Unit} (h : Flat ε A) (l : ε ≤ δ) : Flat δ A :=
  ⟨h.pos, fun K => le_trans (by have := h.pos; gcongr) (h.le K)⟩

variable [Countable I]

theorem share_eq (a : I → k.Sub ι) (J) : (ultrafilterLimitMean 𝒰).share a J = exc (udiag 𝒰 k J) (ulim 𝒰 a) :=
  ultrafilterLimitMean_eq (by simpa using tendsto_exc_ultralimit 𝒰 (fun _ => J) a)

variable [Complete k] [Complete k']

theorem rawHull_eq (Λ : ℝ) (N : k.Sub ι) (a : I → k.Sub ι) : rawHull (udiag 𝒰 k).range Λ (udiag 𝒰 k N) (ulim 𝒰 a) = (ultrafilterLimitMean 𝒰).hull Λ N a :=
  (Function.Surjective.iInf_congr (fun K : k.Sub ι => (⟨udiag 𝒰 k K, SitedFieldEmbedding.range_self _ K⟩ : {K : (FieldUltrapower 𝒰 k).Sub ι // (udiag 𝒰 k).range K}))
    (fun ⟨_, K, _, e⟩ => ⟨K, Subtype.ext e⟩) fun K => by simp [share_eq]).symm

theorem rawHull_map (f : SitedFieldEmbedding k k') (N : k.Sub ι) (A : (FieldUltrapower 𝒰 k).Sub ι) (l : 0 ≤ Λ) :
    rawHull (udiag 𝒰 k').range Λ (udiag 𝒰 k' (f N)) (f.upow 𝒰 A) = rawHull (udiag 𝒰 k).range Λ (udiag 𝒰 k N) A := by
  obtain ⟨a, _, rfl⟩ := exists_ultralimit_eq A
  rw [SitedFieldEmbedding.uprod_ultralimit, rawHull_eq, rawHull_eq, Weight.hull_emb]

variable {A : (FieldUltrapower 𝒰 k).Sub Unit}

theorem flat_iff (p : rk A < 1) : Flat ε A ↔ 1 - ε ≤ rawHull (udiag 𝒰 k).range (1 - rk A)⁻¹ ⊤ A := by
  have q := sub_pos.2 p
  have (K : k.Sub Unit) : (1 - rk A) * (rk K - ε) ≤ exc (udiag 𝒰 k K) A ↔ 1 - ε ≤ exc ⊤ (udiag 𝒰 k K) + (1 - rk A)⁻¹ * exc (udiag 𝒰 k K) A := by
    rw [← le_inv_mul_iff₀ q, excess_of_ge₂ le_top]; simp; constructor <;> intro <;> linarith
  exact ⟨fun h => le_rawHull fun _ ⟨K, _, e⟩ => e ▸ (this K).1 (h.le K),
    fun h => ⟨p, fun K => (this K).2 (h.trans (rawHull_le (by positivity) (SitedFieldEmbedding.range_self _ K)))⟩⟩

theorem Flat.map (h : Flat ε A) (f : SitedFieldEmbedding k k') : Flat ε (f.upow 𝒰 A) := by
  have := rawHull_map f ⊤ A (inv_nonneg.2 (sub_pos.2 h.pos).le)
  simp only [Lax.map_top] at this
  rw [flat_iff (by simpa using h.pos), Emb.rk_eq, this, ← flat_iff h.pos]; exact h

variable {C C' X : k.Sub ι} {Y Y' : (FieldUltrapower 𝒰 k).Sub ι}

namespace Presents

omit [Countable I] [Complete k] in
theorem mono (h : Presents δ A C Y) (l : δ ≤ δ') : Presents δ' A C Y :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_left l (sub_nonneg.2 (rk_le_one A))), by linarith [h.2]⟩

theorem near (h : Presents δ A C Y) (i : Indep Y A) (j : Indep Y' A) : Presents (δ + dist Y Y') A C Y' := by
  refine ⟨?_, by linarith [h.2, abs_le.1 (abs_rk_sub_le Y Y')]⟩
  have := excess_sup_pow₂ i j
  simp only [sup_comm _ (A.pow ι)] at this
  nlinarith [excess_triangle₄ (udiag 𝒰 k C) (A.pow ι ⊔ Y) (A.pow ι ⊔ Y'), h.1, excess_le_dist₂ Y Y', rk_le_one A]

end Presents
end RankTwoForms.Hybrid.MultiSurfaceFunctions
