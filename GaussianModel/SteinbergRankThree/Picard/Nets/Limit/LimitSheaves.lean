import GaussianModel.SteinbergRankThree.Picard.Nets.Limit.FrameLimits
import GaussianModel.SteinbergRankThree.Picard.Nets.Limit.LocalOperators
import GaussianModel.SteinbergRankThree.Picard.Nets.Stars.Exactness.Defs
import GaussianModel.SteinbergRankThree.Picard.Nets.Stars.Factors.Basic
import GaussianModel.SteinbergRankThree.Picard.Nets.Degrees
import GaussianModel.SteinbergRankThree.Picard.Nets.CoxRing
import GaussianModel.SteinbergRankThree.Picard.Modules.Sheaves

noncomputable section

namespace SteinbergRankThree.Picard

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Lam Filter Topology Set Function
open scoped NNRat

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {𝒰 : Ultrafilter ℕ} {Ω : Lin} [Tensor Ω] [Complete Ω] {P ι : Type}
  [MulAction 𝔾 P] {S : Surface Ω 𝔾 P} {v : S.Var} [Fintype ι] [DecidableEq ι] {B : ℕ}

def ratio (μ : admissible ι) (r : ℕ+) (a : ι) : ℚ≥0 := degree μ a / (r : ℕ)

def widths (B : ℕ) (s : ℝ) (d : ι → ℚ≥0) (a : ι) : ℝ := (1 ⊔ s) / rate * (1 ⊔ (2⁻¹ + (d a : ℝ) ⊓ B))

namespace RescaledFrameLimit

variable (τ : RescaledFrameLimit K 𝒰 v)

abbrev step (s : ℝ) (r : ℕ+) (n : ℕ) : Width := ⟨τ.t n * (1 ⊔ s) / rate / r, have := τ.pos n; have := rate_pos; by positivity⟩

abbrev extra (s : ℝ) (n : ℕ) (_ : ι) : ℝ := τ.t n * (1 ⊔ s) / rate / 2

variable (ι B) in
structure Scales where
  win (s : ℝ) : τ.Window (widths (ι := ι) B s)

theorem exists_scales {R : ℝ → Set Site} (c : ∀ s, (R s).Countable) : ∃ 𝒮 : τ.Scales ι B, ∀ s a, Disjoint ((𝒮.win s).sites a) (R s) := by
  have := rate_pos
  choose 𝒲 h using fun s => τ.exists_window (w := widths (ι := ι) B s) (B := (1 ⊔ s) / rate * (1 ⊔ (2⁻¹ + B : ℝ)))
    (fun _ _ => by unfold widths; exact ⟨by positivity, by grw [inf_le_right]⟩) (c s)
  exact ⟨⟨𝒲⟩, h⟩

instance : Nonempty (τ.Scales ι B) := (τ.exists_scales fun _ => countable_empty).nonempty

namespace Scales

variable {τ} (𝒮 : τ.Scales ι B) {μ ν : admissible ι} {r : ℕ+} {s : ℝ}

abbrev sites (s : ℝ) : Set Site := ⋃ a, (𝒮.win s).sites a

@[ext] structure Sheaf where
  deg : ι → ℚ≥0
  space : ℝ → Ω.Sub Unit
  const (s : ℝ) : v.const (space s)
  «on» (s : ℝ) : On (𝒮.sites s) (space s)
  le (s : ℝ) (a) : space s ≤ ((𝒮.win s).frame deg a).space

@[simps] def sheaves (s : ℝ) : Modules.Sheaves v ι 𝒮.Sheaf where
  frame X := (𝒮.win s).frame X.deg
  space X := X.space s
  unit _ := (𝒮.win s).unit
  sites := 𝒮.sites s
  countable := countable_iUnion (𝒮.win s).countable
  mem _ _ := ((𝒮.win s).lim ..).mem
  unit_eq _ := (𝒮.win s).unit_eq _
  sites_le _ a := ((𝒮.win s).frame_sites ..).trans_subset (subset_iUnion _ a)
  disjoint _ := by simpa only [Window.frame_sites] using (𝒮.win s).disjoint
  const X := X.const s
  «on» X := X.on s
  le X := X.le s

abbrev term (μ : admissible ι) (r : ℕ+) (s : ℝ) (n : ℕ) : ((𝒮.win s).roots n).At := (𝒮.win s).term n (ratio μ r)

@[simps] def line (μ : admissible ι) (r : ℕ+) : 𝒮.Sheaf where
  deg := ratio μ r
  space s := τ.sub fun n => (𝒮.term μ r s n).line (τ.extra s n) (τ.step s r n) μ
  const _ := τ.const_sub _
  «on» s := τ.on_sub fun n => by simpa only [Window.roots_sites] using (𝒮.term μ r s n).on_sub _
  le s a := ((𝒮.win s).lim _ a).space ▸ τ.sub_mono fun _ => (Roots.At.sub_le ..).trans (Roots.At.space_le _ a)

end Scales
end RescaledFrameLimit
end SteinbergRankThree.Picard
