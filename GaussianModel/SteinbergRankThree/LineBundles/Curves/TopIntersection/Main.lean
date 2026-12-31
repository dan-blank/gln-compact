import GaussianModel.SteinbergRankThree.LineBundles.Curves.IntersectionNumbers.Main
import GaussianModel.SteinbergRankThree.LineBundles.Curves.TopIntersection.EulerKoszulExactness

noncomputable section
namespace SteinbergRankThree.Bundles.Curves
open CategoryTheory Filter Topology NefGradedModule Function
universe u
variable {M M' : Weights} {R : Type u} [Ring R] [Length R] {e e' : ℕ} {P Q N T : NefGradedModule M R} {C C' : Coefficients} {a b : M.nef} {δ ε : M.Vert}

structure NefGradedModule.IsTop (T : NefGradedModule M R) {n : ℕ} (B : M.Vert →+ MultilinearMap ℤ (fun _ : Fin n => M.Λ) ℝ) : Prop where
  eq {a b : M.nef} {δ} : 0 ≤ δ → b - a = M.wt δ → ∀ μ : Fin n → M.nef,
    B δ (μ ·) = ∑ I : Finset (Fin n), (-1) ^ (n - I.card) * ((T.quot a b).length (∑ i ∈ I, μ i)).toReal
  tendsto {a b : M.nef} {δ} : 0 ≤ δ → b - a = M.wt δ → ∀ μ : M.nef,
    Tendsto (fun k : ℕ => n.factorial * ((T.quot a b).length (k • μ)).toReal / k ^ n) atTop (𝓝 (B δ fun _ => μ))
  nonneg {δ μ} : 0 ≤ δ → (∀ i, μ i ∈ M.nef) → 0 ≤ B δ μ
  perm (δ μ) (g : Equiv.Perm (Fin n)) : B δ (μ ∘ g) = B δ μ
  exchange (δ ε μ i) : B δ (update μ i (M.wt ε)) = B ε (update μ i (M.wt δ))
  eq_zero {δ μ} (I : Set (Fin n)) (s : Fin n → M.S) : 0 ≤ δ → M.Generates M.nef (insert (1, M.wt δ) ((fun i => (s i, μ i)) '' I)) → B δ μ = 0

end SteinbergRankThree.Bundles.Curves
