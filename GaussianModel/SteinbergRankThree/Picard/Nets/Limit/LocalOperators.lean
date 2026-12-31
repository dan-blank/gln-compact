import GaussianModel.SteinbergRankThree.Picard.Nets.Limit.Basic
import GaussianModel.SteinbergRankThree.Picard.Nets.Stars.Exactness.SubspaceComplexes
import GaussianModel.SteinbergRankThree.Picard.Modules.Defs
import GaussianModel.SteinbergRankThree.Surface.Extension.GenericPoints
import GaussianModel.SteinbergRankThree.Descent.BaseChange.GroundFieldComparison

noncomputable section

namespace SteinbergRankThree

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Finset

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {P P' : Type}

namespace Picard.RescaledFrameLimit

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {𝒰 : Ultrafilter ℕ} [MulAction 𝔾 P] {S : Surface Ω 𝔾 P} {v : S.Var}
  {τ : RescaledFrameLimit K 𝒰 v}

omit [Datum] in
theorem _root_.SteinbergRankThree.Picard.Modules.exact_zero_iff_le {L : Lin} [Ranked L] {h} {t : ℕ → Fin h → L.Map Unit Unit} {N Z} : Modules.Exact t N Z 0 ↔
    Stars.chains h N ⊓ (Stars.diff t).preimage (Stars.chains h Z) ≤ (Stars.diff t).image (Stars.chains h N) ⊔ Stars.chains h Z := by
  have e (x I) : (fun _ => Stars.diff t x I) = Modules.koszul t (fun I _ => x I) I := by ext; simp [Stars.diff_apply, Modules.koszul]
  simp only [SetLike.le_def, Lin.Sub.mem_inf, Lin.Sub.mem_sup, Lin.Map.mem_preimage, Lin.Map.mem_image, Stars.mem_chains, e]
  refine ⟨fun ⟨R, r, k⟩ x m => ?_, fun k => ⟨⊥, by simp, fun f a b => ?_⟩⟩
  · obtain ⟨g, y, o, k⟩ := k _ m.1 m.2
    obtain rfl : y = 0 := by simpa [rk_eq_zero.1 (r.antisymm (rk_nonneg _))] using o
    exact ⟨_, ⟨(g · ()), fun I => (k I).1, rfl⟩, _, fun I => by convert (k I).2; simpa using congrFun (e (g · ()) I) (), add_sub_cancel ..⟩
  · obtain ⟨_, ⟨g, m, rfl⟩, z, n, k⟩ := @k (f · ()) ⟨a, b⟩
    exact ⟨fun I _ => g I, 0, zero_mem _, fun I => ⟨m I, by convert n I; simp [← e, ← congrFun k I]⟩⟩

variable (τ) in
theorem exact {h} {t : ℕ → ℕ → Fin h → K.Map Unit Unit} {N Z : ℕ → ℕ → K.Sub Unit} (k : ∀ n, Modules.Exact (t n) (N n) (Z n) 0) :
    Modules.Exact (fun a c => τ.map (t · a c)) (fun a => τ.sub (N · a)) (fun a => τ.sub (Z · a)) 0 := by
  simp only [Modules.exact_zero_iff_le] at k ⊢
  simpa [Stars.chains, Stars.diff] using τ.sub_mono k

end Picard.RescaledFrameLimit
end SteinbergRankThree
