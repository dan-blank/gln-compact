import GaussianModel.Cohomology.Varieties.Geometry.Model
import GaussianModel.Cohomology.Variety.Smooth

set_option backward.isDefEq.respectTransparency false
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

section
variable [X.Graded]

theorem smooth_iff : X.Smooth ↔ X.var.IsSmooth := ⟨fun h => ⟨fun x _ => @Smooth.smooth _ _ _ h _ x.isPrime (X.isPoint_iff.2 x.relevant)⟩,
  fun h => ⟨Graded.finite, Graded.homogeneous, fun _ _ p => h.out.isSmoothAt (X.isPoint_iff.1 p) bot_le⟩⟩

theorem Model.smooth_iff [V.Projective] (m : X.Model V) : X.Smooth ↔ V.IsSmooth :=
  X.smooth_iff.trans ⟨isSmooth_of_inverse m.hom_inv m.inv_hom, isSmooth_of_inverse m.inv_hom m.hom_inv⟩

end

theorem Smooth.prod (a : X.Smooth) (b : Y.Smooth) : (X ⊠ Y).Smooth :=
  have := a.graded; have := b.graded; have := smooth_iff.1 a; have := smooth_iff.1 b
  ((Model.refl X).prod (.refl Y)).smooth_iff.2 inferInstance

end GaussianCohomology.Statement.Variety
