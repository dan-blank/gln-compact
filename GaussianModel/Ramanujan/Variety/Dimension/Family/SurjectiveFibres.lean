import GaussianModel.Ramanujan.Variety.Dimension.Family.CommonField
import GaussianModel.Ramanujan.Variety.Dimension.Family.HorizontalPoints
import GaussianModel.Ramanujan.Variety.Dimension.Constructions

noncomputable section
namespace RamanujanBound.Variety.Family
open Function TensorProduct
variable {k : Type} [Field k] {P X : Variety k} {ι K L : Type} (F : P.Family ι) [CommRing K] [Algebra k K] [CommRing L] [Algebra k L]
  {a : ι → K} {b : ι → L} (f : Map P X) [f.Linear]

theorem fibreTo_algebraMap (z : K) : (F.fibreTo a f).ring (algebraMap K _ z) = algebraMap K _ z := Map.Linear.commutes z
theorem fibreTo_extendMap (s : X.A) : (F.fibreTo a f).ring ((X.extendMap K).ring s) = (F.fibreMap a).ring (f.ring s) := rfl

theorem mem_pt_fibre (y : (F.fibre a).Point) {s : P.A} : s ∈ ((F.fibreMap a).pt y).ideal ↔ (F.fibreMap a).ring s ∈ y.ideal := by
  rw [Map.pt_comp, mem_pt_extendMap, ideal_pt_cut]
  rfl

end RamanujanBound.Variety.Family
