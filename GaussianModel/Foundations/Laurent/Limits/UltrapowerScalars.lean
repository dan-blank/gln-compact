import GaussianModel.Foundations.Laurent.Series.Ultrapower

namespace GaussianFoundations.Laurent
open Set Function Filter Topology MulAction
variable {R ι : Type} [OpField R] [Countable ι] {x a b c e a' b' c' e' : R} {ε : ℝ}

namespace UltraPower
variable (U : Ultrafilter ι)

noncomputable def mkScalar : (ι → Scalar R) →+* Scalar (UltraPower R U) :=
  ((mk U).comp ((algebraMap (Scalar R) R).compLeft ι)).codRestrict (lying _ ∅) fun s => Lies.of_fixed fun g => by simp; rfl

@[simp] theorem algebraMap_mkScalar (s : ι → Scalar R) : algebraMap _ (UltraPower R U) (mkScalar U s) = mk U fun i => algebraMap _ R (s i) := rfl
@[simp] theorem mkScalar_const (s : Scalar R) : mkScalar U (fun _ => s) = (diag U).scalar s := rfl

end UltraPower
end GaussianFoundations.Laurent
