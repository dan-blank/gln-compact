import GaussianModel.Cohomology.Varieties.Geometry.Model
import GaussianModel.Cohomology.Variety.Smooth

namespace GaussianCohomology.Statement.Variety
open RamanujanBound.Variety (Map Point)

variable {k : Type} [Field k] {X Y : Variety k} {V W : RamanujanBound.Variety k} {d : ℕ}

theorem isSmooth_of_inverse [W.Projective] {f : Map V W} [f.Linear] {g} (a : f.comp g = .id W) (b : g.comp f = .id V) (h : W.IsSmooth) : V.IsSmooth :=
  V.isSmooth_iff.2 fun _ => f.isSmoothAt (.comp (.of_bijective (Function.bijective_iff_has_inverse.2
    ⟨g.ring, fun x => congr(($a).ring x), fun x => congr(($b).ring x)⟩)) (RingHom.formallySmooth_algebraMap.2 inferInstance)) (W.isSmooth_iff.1 h _)

theorem pureDim_of_inverse {f : Map V W} {g} (a : f.comp g = .id W) (b : g.comp f = .id V) (h : W.PureDim d) : V.PureDim d := fun x m =>
  let e := Equiv.toOrderIso ⟨f.pt, g.pt, fun x => by simpa using congr(($b).pt x), fun x => by simpa using congr(($a).pt x)⟩
    (fun _ _ => f.pt_mono) fun _ _ => g.pt_mono
  (congrArg ENat.toNat (Order.coheight_orderIso e x)).symm.trans (h _ (e.isMin_apply.2 m))

end GaussianCohomology.Statement.Variety
