import GaussianModel.FormsAsCovers.ShtukaSquare.Skoda.ReesLatticeAction
import GaussianModel.FormsAsCovers.ShtukaSquare.Skoda.CountableSpaces

noncomputable section
namespace FormsAsCovers.Blur.Skoda
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Place Grand.Volume Filter Topology Finset
open Grand.Variety (Consts)
open scoped Pointwise

variable {K F L I : Type} [OpField K] [OpField F] [Consts K F] [CField L] {𝒰 : Ultrafilter I} {𝓒 : Counter K F 𝒰} {d : ℕ} {𝓦 : Polar 𝓒 d}
  {A : ℕ → ℕ → Set (I → F)} {t N o : ℕ} {Λ : ℝ}

variable (𝓦 A t N o) in
structure Cycle where
  G : ZMod (N + 1) → ℕ → I → Finset F
  sub (m s) : 𝓒.Sub (G m s) (𝓦.W (s + o))
  top (m) : 𝓒.Sub (𝓦.W (t + o)) (G m t)
  up (m s) : 𝓒.Sub (G m s) (G (m + 1) (s + 2))
  down (m s) : 𝓒.Sub (G m s) (G (m + -1) (s + 2))
  secs {c a} : 𝓒.Sub (single c) (𝓦.W a) → ∀ m s, Takes 𝓒 c (G m s) (G m (s + a))
  gens (j a : ℕ) : ∀ c ∈ A j a, ∀ m s, Takes 𝓒 c (G m s) (G (m + j) (s + (j + a)))

variable [Countable I] (j : InPower K F L 𝒰)

def Polar.Sec (𝓦 : Polar 𝓒 d) (q : ℝ) (s : L) : Prop := ∃ (c : I → F) (k a a' : ℕ), UltraPower.mk 𝒰 c = j.hom s ∧ 𝓒.Sub (single c) (𝓦.W a') ∧ 0 < k ∧ a ≤ k * q ∧
  ∀ c', IsPower c k c' → 𝓒.Sub (single c') (𝓦.W a)

variable [GaussianFoundations.Unbounded (𝒰 : Filter I)]

end FormsAsCovers.Blur.Skoda
