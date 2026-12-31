import GaussianModel.SteinbergRankThree.Picard.Modules.FlatRoots

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {ι κ Λ : Type} [Fintype ι]

theorem IsRegular.eventually [DecidableEq ι] {𝓛 : LeafFamily v} {β} {M : ℝ → Sheaves v ι Λ} {d} {h : ℕ} {t : ℝ → ℕ → Fin h → _} (x : IsRegular 𝓛 β M d t) {u}
    (top : Tendsto u (hyperfilter ℕ) atTop) (B : ι → ThinBranchSequence 𝓛 u) (q : ∀ n, (M (u n)).Apart fun i => ((B i).b n).sites) :
    ∀ᶠ n in hyperfilter ℕ, (M (u n)).ExactOn (u n • β) (fun i => (B i).b n) (fun i => (B i).k) d (t (u n)) := by
  obtain ⟨C, N, m, x⟩ := x.exact fun i => (B i).I
  filter_upwards [top.eventually x, eventually_all.2 fun i => ((B i).thin.peaks C).and (eventually_all.2 fun j =>
    ((B i).thin.start j).choose_spec.and ((((B i).thin.long j).eventually_ge_atTop ((B i).k j + 𝓛.h)).and ((B i).thin.thin j m)))] with n x y
  exact x _ ⟨fun i => (B i).thin.root n, fun i j => ((y i).2 j).2.2, fun i j => ((y i).1.1 j).trans ((y i).2 j).1.1, fun i => ((q n).apart i).symm,
    (q n).disjoint⟩ _ fun i j => ((y i).2 j).2.1

end SteinbergRankThree.Picard.Modules
