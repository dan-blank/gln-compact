import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.LayeredBoxes
import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.LegPencils

noncomputable section

namespace FormsAsCovers.Summit.Far.Wild.Base

open GaussianFoundations.Laurent Grand Grand.Limit Filter FormsAsCovers.Graph NumberField
open GaussianFoundations (Lin World)
open FormsAsCovers.Tests.Hecke (Good)

variable {L : Lin} [World L] [Arith L] {n M : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} {𝓗 : Grand.Setting L (base n)} {S : Total.Surface L n}
  [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] (T : Total 𝓖 𝓗 S) (full : T.IsFull) [NeZero M] [Subsingleton (InfinitePlace (Fld n))] {G : Good n M}

variable {T full} in
theorem legs_mild {A : (chained T full).counted.Atlas} (Y slow mem) : (legs A G Y slow mem).A ∈ mild (chain T full) :=
  have k := isChains T full
  have plus {φ} (l : ∀ p, IsFinite (chain T full p) → 0 ≤ (chain T full p).val φ) (m) : (-orders (chain T full) φ) ⊔ 0 ∈ mild (chain T full) :=
    sup_mild ⟨(convex_val k φ).2, fun p f => neg_nonpos.2 (l p f), hasPole_legs G _ m⟩ (zero_mem _)
  add_mem (plus (fun _ f => (legs_nonneg k G f).1) (.inr (.inr rfl))) (plus (fun _ f => (legs_nonneg k G f).2) (.inr (.inl rfl)))

end FormsAsCovers.Summit.Far.Wild.Base
