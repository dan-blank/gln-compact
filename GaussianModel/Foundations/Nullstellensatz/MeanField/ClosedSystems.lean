import GaussianModel.Foundations.Nullstellensatz.MeanField.GibbsState
import GaussianModel.Foundations.Nullstellensatz.Spins.Limit
import GaussianModel.Foundations.Nullstellensatz.Flat.Defs
import GaussianModel.Foundations.Statement.Nullstellensatz.ClosedSystems

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open _root_.GaussianFoundations.Flag Galois Set Filter Topology

namespace ClosedSystem
variable {K L Ω : Lin} [Tensor K] [Tensor L] [Complete L] [Tensor Ω] [Complete Ω] {s : ClosedSystem K} {j : SitedFieldEmbedding K L} {ρ : RankOneConstantFlag L}

theorem Solves.image (h : s.Solves j ρ) (σ : SitedFieldEmbedding L Ω) : s.Solves (σ.comp j) (img σ.toEmb ρ) :=
  have e := Map.isEmb_ofEmb (ι := Unit) σ.toEmb
  ⟨⟨fun t => σ.on (h.state.on t), IsWeight.map h.state.bounded _, (e.mean ρ).trans h.state.mean⟩, fun b m => (h.bound b m).map _,
    by simpa only [Nullstellensatz.entropy, e.law] using h.entropy,
    fun i => s.P.img_statePower h.state.bounded σ _ ▸ (h.pair i).trans (e.pair ..).ge⟩

theorem Solves.exists_flat [Complete K] (h : s.Solves j ρ) (H : ExistsFlatSpecialisation) (rich : Rich K) : ∃ (E : Extension K) (ρ : _), E.IsFlat ∧ s.Solves E.j ρ :=
  let ⟨E, ρ', f, x, b, e, p⟩ := H K rich s.P ⟨L, j⟩ ρ h.state
  ⟨E, ρ', f, x, fun c m => b c (h.bound c m), fun c m => (h.entropy c m).trans e, fun i => (h.pair i).trans (p _ _ (s.isTest i))⟩

end ClosedSystem

end GaussianFoundations.Nullstellensatz
