import GaussianModel.FormsAsCovers.ShtukaSquare.GaussPoints.Grid
import GaussianModel.FormsAsCovers.ShtukaSquare.GaussPoints.ResidueField

noncomputable section
namespace FormsAsCovers.Blur.Gauss
open Grand Grand.Mirror GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Finset Function 𝔸 Matrix NumberField Lifting
open Far hiding res
open GaussianFoundations.Integers (constants primesIn mem_primesIn)
open GaussianFoundations.Motives (Qbar)
open Growth (cube mem_cube Shaped Boxed)
open scoped BigOperators

variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {n : ℕ} [HasField n] [NeZero n] (t : FarTest L n) {ε : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ]
  {K : Set (Fin n → 𝔸)}

omit [NeZero n] in
variable {W t} in
theorem genericityDefect_le (sub : ∀ s, tsupport (t.label s).1 ⊆ K) (k : IsCompact K) {p} {𝕜 : Residue W p} {g} (low : ∀ x, address g x ∈ K → IsLow p x) {s : ℝ} (s0 : 0 < s) (z : 0 ≤ ε)
    {α : Fin n → ℤ} {u : ℤ} (ne : (u : ZMod p) ≠ 0) (inj : Set.InjOn (res p α) (address g ⁻¹' K))
    (l : t.value 𝕜.neutral (𝕜.farModel g (u • α) s) ≤ genericCount W t + ε) : genericityDefect t K 𝕜 g s (α ·) ≤ ε := by
  have e x (m : address g x ∈ K) : res p α x = res p (integerLift (α · : _ → ZMod p)) x := by simp [res_eq (low x m)]
  rw [𝕜.value_eq_countOn t (vectors_subset g sub k), 𝕜.countOn_congr t (mul_pos s0 (density_pos g)) ne (a := res p (integerLift (α · : _ → ZMod p))) fun x m => by
    rw [Set.Finite.mem_toFinset] at m; rw [(low x m).res_smul, e x m], ← 𝕜.value_eq_countOn t (vectors_subset g sub k)] at l
  rw [genericityDefect, ite_eq_left (inj.congr e)]; exact min_le_of_left_le (max_le (by linarith) z)

variable (n σ) in
structure Stage (β : Set (GL (Fin n) 𝔸)) (γ : GL (Fin n) 𝔸) (C R : ℝ) where
  p : Nat.Primes
  𝕜 : Residue W p
  valued : IsValued 𝕜
  (Y Z : Cycle n 𝕜 σ)
  (M B : ℕ)
  grid : Grid Y Z β M B
  X : ℝ
  one_le : 1 ≤ X
  lattice : Y.g = γ * shrink n X
  scale_left : Y.scale = 1
  scale_right : Z.scale = X ^ n
  density_right : X ^ n * density Z.g = p
  side : (M : ℝ) ∈ Set.Icc ((R * X) ^ n) ((2 * R * X) ^ n)
  many : M ^ Fintype.card σ ≤ C * Fintype.card grid.P
  box : p ≤ C * (B * M) ∧ B * M ≤ C * p
  lifts (j k) : ∃ x, 𝕜.Lifts (grid.cross j k).g (grid.cross j k).α x

variable {W} in
def Stage.flaws {β γ C R} (S : Stage W n σ β γ C R) (K : Set (Fin n → 𝔸)) (j : S.grid.P × (σ → Fin S.B)) : ℝ :=
  genericityDefect t K S.𝕜 S.Y.g S.Y.scale (chart S.Y.red (S.grid.dir j.1)) + genericityDefect t K S.𝕜 S.Z.g S.Z.scale (chart S.Z.red (S.grid.slide j.1 j.2))

end FormsAsCovers.Blur.Gauss
