import GaussianModel.SteinbergRankThree.Surface.Uniqueness.ThickKernels
import GaussianModel.MaassForms.Curve.IsomorphicFrames
noncomputable section
namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var) {I : Type}
  {T T' : Frame Ω G P} {ψ E : I → Profile G} {N A Q D N' A' Q' D' : Ω.Sub Unit} {Θ : Ω.Sub (Unit ⊕ Unit)} {ε Λ u : ℝ}

structure Fills (T : Frame Ω G P) (ψ E : I → Profile G) (ε Λ u : ℝ) (N A Q D : Ω.Sub Unit) : Prop where
  mem : T ∈ v.frames
  fits (i) : S.Fits T (ψ i)
  const_Q : v.const Q
  const_D : v.const D
  field : v.field A
  off : On T.sitesᶜ Q
  le : T.space ⊓ Q ≤ N
  relations : D ≤ A
  disjoint : T.space ⊓ Q ⊓ D = ⊥
  rank : rk (T.space ⊓ Q) = u
  upper : exc N D ≤ u + 3 * (ε * u)
  vanishes (i) : v.Vanishes (E i) (T.K v.pt (ψ i)) A
  detects (i) {Y B} : Y ≤ T.space ⊓ Q → v.Vanishes (E i) Y B → exc Y (T.K v.pt (ψ i)) ≤ 2 * Λ * exc B A + ε * u

namespace Fills
variable {v} (h : v.Fills T ψ E ε Λ u N A Q D) (h' : v.Fills T' ψ E ε Λ u N' A' Q' D')
include h

theorem excess_le_three_mul : exc N (T.space ⊓ Q ⊔ D) ≤ 3 * (ε * u) := by
  rw [sup_comm, exc_sup_eq_sub_of_le h.le, excess_eq_rank_sub_rank_inf₂ (_ ⊓ Q), h.disjoint, h.rank, rk_bot]
  linarith [h.upper]

theorem rk_K (i) : rk (T.K v.pt (ψ i) ⊓ Q) = (1 - (ψ i).area / T.width ^ 2) * u := by
  rw [← h.rank, (On.indep_compl T.on_space h.off).rk_inf, (On.indep_compl (T.on_K ..) h.off).rk_inf, S.rk_K (h.fits i), T.rk_space]
  field_simp [T.width_pos.ne']

include h'
variable (w : T'.width = T.width) (l : 0 ≤ Λ) (c : v.const Θ) (t : Θ.relImage ⊤ ≤ N') (a : Λ * exc (Θ.relImage A) A' ≤ ε * u)
  (b : u - ε * u ≤ rawHull v.const Λ (Θ.relImage N) A')
include w l c t a b

end Fills
end SteinbergRankThree.Surface.Var
