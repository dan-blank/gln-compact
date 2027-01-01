import GaussianModel.AllRanks.Volume.SystemIntersection
import GaussianModel.AllRanks.ModeratePlaces.Moderate

noncomputable section
namespace FormsAsCovers.Blur.Skoda
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Volume Filter MeasureTheory
open Grand.Variety (Consts)
open scoped Pointwise

section
variable {K F I : Type} [OpField K] [OpField F] [Consts K F] {𝒰 : Ultrafilter I} (𝓒 : Counter K F 𝒰)

structure Graded where
  W : ℕ → I → Finset F
  one (s : ℕ) : 𝓒.Sub 1 (W s)
  copy (g : I → 𝔖) (s : ℕ) : 𝓒.Sub (g • W s) (W s)
  mul {M N : I → Finset F} {a s : ℕ} : 𝓒.Sub M (W a) → 𝓒.Sub N (W s) → Apt M N → 𝓒.Sub (M * N) (W (a + s))

structure Polar (d : ℕ) extends Graded 𝓒 where
  vol : ℝ
  pos : 0 < vol
  dim : d ≠ 0
  mult (s : ℕ) : 𝓒.HasMult (W s) (vol * s ^ d)

def IsPower (b : I → F) (l : ℕ) (c : I → F) : Prop := ∀ i, IsPow (b i) l (c i)

variable {𝓒}

structure Filtration (𝓦 : Graded 𝓒) where
  X : ℕ → ℕ → I → Finset F
  zero (t : ℕ) : 𝓒.Sub (𝓦.W t) (X 0 t)
  le (j t : ℕ) : 𝓒.Sub (X j t) (𝓦.W (j + t))
  anti (j i t : ℕ) : 𝓒.Sub (X (j + i) t) (X j (t + i))
  copy (g : I → 𝔖) (j t : ℕ) : 𝓒.Sub (g • X j t) (X j t)
  mul {M N : I → Finset F} {i j s t : ℕ} : 𝓒.Sub M (X j t) → 𝓒.Sub N (X i s) → Apt M N → 𝓒.Sub (M * N) (X (j + i) (t + s))

end

end FormsAsCovers.Blur.Skoda
