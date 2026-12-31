import GaussianModel.FormsAsCovers.ShtukaSquare.Curves.SchwarzLiouville
import GaussianModel.FormsAsCovers.ShtukaSquare.Curves.Labels
import GaussianModel.FormsAsCovers.ShtukaSquare.Curves.Chains
noncomputable section
namespace FormsAsCovers.Blur.Curves
open Grand GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois QuaternionForms Set Filter Topology MeasureTheory
open Maass (Profile)
open Hodge (height shortTime)
open scoped Pointwise
variable {E : Type} [VField E] {n : ℕ} [NeZero n] {α α' : Profile (FarGroup n)} {W δ : ℝ} {U Q : Set (V n)}

structure Jets.Good [HasField n] (J : Jets E α W) (c : Chain n) (η δ : ℝ) (B : Set (V n)) : Prop where
  chain : IsChainOf J.line c
  generic : Hodge.IsGeneric c
  sound : ∃ ν, Far B δ ν ∧ J.Sound η δ ν

variable [HasField n] (α₀ : Profile (FarGroup n)) {a : ℕ}

theorem legless {c : Chain n} (h : Hodge.IsGeneric c) : Legless c := ⟨h.proper, h.anomaly _, h.anomaly' _⟩

end FormsAsCovers.Blur.Curves
