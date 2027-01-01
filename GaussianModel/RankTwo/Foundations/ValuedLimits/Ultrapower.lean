import GaussianModel.RankTwo.Foundations.ValuedLimits.Basic
import GaussianModel.RankTwo.Foundations.ValuedLimits.ReducedTests

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField

variable {I ι κ : Type} [Finite ι] [Finite κ] {𝒰 : Ultrafilter I} {s c : ℝ}

section
variable {K K' K'' : Lin} [Tensor K] [ValuedField K] [Tensor K'] [ValuedField K'] [Tensor K''] [ValuedField K'']

structure IsScalingEmbedding (σ : SitedFieldEmbedding K K') (c : ℝ) : Prop where
  pos : 0 < c
  test_eq {s : ℝ} {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : K.Sub ι) : 0 < s → test s f (σ X) = test (s * c) f X

namespace IsScalingEmbedding
variable {σ : SitedFieldEmbedding K K'} (h : IsScalingEmbedding σ c) (f : Mat ι κ) (X Y : K.Sub ι)

protected theorem id : IsScalingEmbedding (.id K) 1 := ⟨one_pos, fun _ _ _ => by rw [mul_one]; rfl⟩

include h

protected theorem comp {τ : SitedFieldEmbedding K' K''} {d} (k : IsScalingEmbedding τ d) : IsScalingEmbedding (τ.comp σ) (d * c) :=
  ⟨mul_pos k.pos h.pos, fun f X p => (k.test_eq f _ p).trans (by rw [← mul_assoc]; exact h.test_eq f X (mul_pos p k.pos))⟩

theorem excMod_eq (p : 0 < s := by positivity) : excMod s (σ X) (σ Y) = excMod (s * c) X Y := by
  rw [excMod_eq_test _ _ p, excMod_eq_test _ _ (mul_pos p h.pos), ← h.test_eq _ _ p, Lax.map_prod, σ.rk_eq]

end IsScalingEmbedding
end

def ValuedLimit.congr {F : I → Lin} [∀ i, Tensor (F i)] {t t' : ∀ i, Tests (F i)} (V : ValuedLimit 𝒰 F t)
    (h : ∀ s > 0, ∀ᶠ i in 𝒰, ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) X, t i s f X = t' i s f X) : ValuedLimit 𝒰 F t' :=
  { V with tendsto_test := fun f X _ _ p => (V.tendsto_test f X p).congr' ((h _ p).mono fun _ h => h f _) }

section
variable {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {θ : I → ℝ}

variable (𝒰 K θ) in
abbrev ValuedProd := ValuedLimit 𝒰 K fun i s => Tests.of (K i) (s * θ i)

variable (𝒰 K) in
theorem exists_valuedProd [ValuedLimits] [Unbounded (𝒰 : Filter I)] (p : ∀ᶠ i in 𝒰, 0 < θ i) :
    ∃ V : ValuedProd 𝒰 K θ, ∀ s, scalarGraph s = V.lim fun i => scalarGraph (s * θ i) := by
  obtain ⟨V, e⟩ := ValuedLimits.of_prevaluations 𝒰 K (fun i => .of (K i)) p
  simp only [Prevaluation.val_power_of, graph_scalarMap, Prevaluation.scalarRel_unit] at e
  exact ⟨V.congr fun s q => p.mono fun i p _ _ _ _ f X => Prevaluation.test_of f X (mul_pos q p), e⟩

end

def ValuedLimit.diagPoint {L : Lin} [Tensor L] {t : I → Tests L} (V : ValuedLimit 𝒰 (fun _ => L) t) : Galois.Point L V.K :=
  (V.point.toPPoint ⊤).after (udiag 𝒰 L) fun _ _ _ => trivial

theorem ValuedLimit.diagPoint_apply {L : Lin} [Tensor L] {t : I → Tests L} (V : ValuedLimit 𝒰 (fun _ => L) t) (X : L.Sub ι) :
    V.diagPoint X = V.lim fun _ => X := by rw [lim, ulim_const_eq_ultrapowerDiagonal]; rfl

variable {K : Lin} [Tensor K] [ValuedField K] {θ : I → ℝ} (f : Mat ι κ) (X : K.Sub ι)

variable (𝒰 K c) in
abbrev ValuedPow := ValuedProd 𝒰 (fun _ => K) fun _ => c

namespace ValuedPow

def diag (V : ValuedPow 𝒰 c K) (p : 0 < c) : SitedFieldEmbedding K V.K := V.diagPoint.toSitedFieldEmbedding fun ι _ X Y => by
  rw [Lin.Sub.sup_eq_map, Lin.Sub.sup_eq_map, ← Lax.map_prod, V.diagPoint_apply]
  exact le_of_tendsto ((tendsto_test_atTop _ _).comp (tendsto_id.atTop_mul_const p))
    ((eventually_gt_atTop 0).mono fun s q => (V.depths_test _ _).le_top_of q (.of_forall fun _ => le_rfl))

variable (V : ValuedPow 𝒰 c K) (p : 0 < c)

theorem diag_apply (X : K.Sub ι) : V.diag p X = V.lim fun _ => X := V.diagPoint_apply X

theorem isScalingEmbedding₂ : IsScalingEmbedding (V.diag p) c := ⟨p, fun f X q => V.diag_apply p X ▸ V.test_lim_eq tendsto_const_nhds q⟩

end ValuedPow

end RankTwoForms
