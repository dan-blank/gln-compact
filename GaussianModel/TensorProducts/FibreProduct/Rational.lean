import GaussianModel.TensorProducts.FibreProductData
import GaussianModel.FormsAsCovers.ShtukaGraph.Bands.Main
import GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.AdelicInvariance

noncomputable section
namespace GaussianTensorProducts
open Grand Grand.𝔸 Grand.Limit NumberField IsDedekindDomain Real Matrix
open FormsAsCovers.Graph (IsGauss RankOne graph step IsProgression)
open FormsAsCovers.Tube (view coords)
open scoped ContDiff

class OverRat (n : ℕ) [HasField n] : Prop where
  out (n) : fdeg n = 1

variable {n q : ℕ} {P : Type} [Divisors P]

theorem IsChains.isUnits {c : P → Chain n} (h : IsChains c) : FormsAsCovers.Tests.Flat.IsUnits c := ⟨h.1, h.2⟩

protected theorem IsChains.mirror {c : P → Chain n} (h : IsChains c) : IsChains fun p => (c p).mirror := ⟨h.isUnits.mirror.1, h.isUnits.mirror.2⟩

namespace OverRat

attribute [scoped instance low] ratField

instance inst [NeZero n] : @OverRat n (ratField n) := ⟨Module.finrank_self ℚ⟩
instance : @RankOne 1 (ratField 1) := ⟨rfl⟩

variable [HasField n] [OverRat n]

instance instBase : OverRat (FormsAsCovers.Graph.base n) := ⟨out n⟩
instance : IsGauss (Fld n) := ⟨.inl (out n)⟩
instance : IsPrincipalIdealRing (𝓞 (Fld n)) := IsGauss.isPrincipal _
instance : Subsingleton (Fin (fdeg n)) := out n ▸ inferInstance

end OverRat

variable {c : Chain n} {g h : GL (Fin n) 𝔸} {s t : ℝ}

theorem stretch_add : stretch n (s + t) = stretch n s * stretch n t := by simp only [stretch, ← map_mul, add_div, exp_add, Units.mk0_mul]

theorem dilation_add : dilation n (s + t) = dilation n s * dilation n t := by simp [dilation, Chain.join, joinGL_mul, stretch_add]

@[simp] theorem dilation_zero : dilation n 0 = 1 := by simpa using dilation_add (n := n) (s := 0) (t := 0)

end GaussianTensorProducts
