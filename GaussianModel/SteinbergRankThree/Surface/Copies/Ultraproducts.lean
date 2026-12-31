import GaussianModel.SteinbergRankThree.Surface.Copies.Basic
noncomputable section
namespace SteinbergRankThree.Frame.IsCopy
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Maass.Copying Filter Topology Function

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P P' I : Type} [MulAction G P] [MulAction G P'] {S A : Set Site}

theorem exists_large {T U : Frame Ω G P} (h : T.IsCopy U) (s : S.Countable) (t : T.sites ⊆ S) (t' : U.sites ⊆ S) (n : A.Infinite) (d : Disjoint S A)
    (E : Finset (Key G P)) {δ : ℝ} (p : 0 < δ) : ∃ (Q Q' : Ω.Sub Unit) (Δ : _), On A Q ∧ On A Q' ∧ On (S ∪ A) Δ ∧
      T.unit * rk Q = U.unit * rk Q' ∧ 1 / 2 ≤ rk Q + rk Q' ∧ ∀ k ∈ E, dist (relImage Δ (T.term k ⊓ Q)) (U.term k ⊓ Q') ≤ δ * rk Q := by
  have o (k) := On.mono (T.on_term k) t
  have o' (k) := On.mono (U.on_term k) t'
  obtain ⟨A', Q, Q', Θ, -, _, _, _, -, q, u, -, near⟩ := h.exists_iso (fun k : E => k.1) p s
  obtain ⟨R, R', r, r', u, l, Δ, -, near⟩ := Sends.large rich_top ⟨Θ, trivial, near⟩ s (fun _ => o _) (fun _ => o' _) ⟨trivial, by sites⟩
    ⟨trivial, by sites⟩ q.1 u
  obtain ⟨_, b, x, y, z⟩ := Site.exists_large ((eventually_on R).and ((eventually_on R').and (eventually_on Δ)))
  obtain ⟨g, f, m⟩ := exists_into (Ω := Ω) s b n d
  refine ⟨_, _, _, (m x).2 r.2, (m y).2 r'.2, (m z).1, by simpa, by simpa only [Emb.rk_eq], fun k j => ?_⟩
  simpa only [Hom.map_relImage, Hom.map_inf, On.fixed (o _) f, On.fixed (o' _) f, Emb.rk_eq] using ((perm g).dist_eq ..).trans_le (near ⟨k, j⟩)

variable {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, Complete (K i)] [∀ i, IsRich (K i)] {T U : ∀ i, Frame (K i) G P}

end SteinbergRankThree.Frame.IsCopy
