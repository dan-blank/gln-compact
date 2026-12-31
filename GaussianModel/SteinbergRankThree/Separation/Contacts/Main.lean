import GaussianModel.SteinbergRankThree.Separation.Contacts.ExactPairContact
import GaussianModel.SteinbergRankThree.Separation.Contacts.ReductionToExactPairs

namespace SteinbergRankThree.Surface
open GaussianFoundations GaussianFoundations.Galois Maass Divisor Filter Topology RankTwoForms RankTwoForms.ValuedField
open scoped Pointwise

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {R : S.Laws} {T : Frame Ω G P} {ψ : Profile G}

namespace Var
variable (m : T ∈ v.frames) (fit : R.Fits T ψ)
include m fit

theorem eventually_of_share (Q : ℝ → (ℝ → Ω.Sub Unit → Ω.Sub Unit → ℝ) → Prop)
    (h : ∀ p : v.Pair, p.Shares T ψ → ∀ {I : Type} (l : Filter I) (c : I → ℝ) (f : I → ℝ → _ → _ → ℝ), Tendsto c l (𝓝 0) →
      (∀ s > 0, ∀ X ∈ v.regular, ∀ Y ∈ v.regular, Tendsto (f · s X Y) l (𝓝 (excMod s (p.x X) (p.y Y)))) → ∀ᶠ t in l, Q (c t) (f t)) :
    ∃ c > 0, ∀ᶠ t in atTop, ∀ (L : Lin) [Tensor L] [ValuedField L] (x y : Ω.Sub Unit → L.Sub Unit), v.IsPair t x y → ∀ θ > 0,
      excMod θ (x (T.K v.pt ψ)) (y (T.K v.pt ψ)) ≤ T.unit * ψ.area / 2 → Q c fun s X Y => excMod (s * θ) (x X) (y Y) := by
  have r := regular_K m (fit.fits m)
  obtain ⟨t, k⟩ := eventually_of_exact (v := v) (fun t f => f 1 (T.K v.pt ψ) (T.K v.pt ψ) ≤ T.unit * ψ.area / 2 → Q (1 / (t.2 + 1)) f) fun p l _ f z k => by
    by_cases s : p.Shares T ψ
    · exact (h p s l _ f z k).mono fun _ q _ => q
    · exact ((k 1 one_pos _ r _ r).eventually_const_lt (not_le.1 s)).mono fun _ a b => (a.not_ge b).elim
  exact ⟨1 / (t.2 + 1), by positivity, k.mono fun _ k L _ _ x y p θ q e => k L x y p θ q (by simpa)⟩

end Var

end SteinbergRankThree.Surface
