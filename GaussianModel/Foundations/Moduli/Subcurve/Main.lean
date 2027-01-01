import GaussianModel.Foundations.Moduli.Subcurve.Smooth
import GaussianModel.Foundations.Moduli.Subcurve.Tangent
import GaussianModel.Foundations.Moduli.Subcurve.Finiteness.Main

noncomputable section
namespace GaussianFoundations.Moduli
open Subcurve GaussianFoundations.Flow
variable {L : Lin} [World L] [Sheaves L] [Places L] {c : SmoothCurve L}

def Subcurve.Seed.smoothCurve (b : Seed c.toCurve) : SmoothCurve L := ⟨b.curve, c.swaps, b.smooth c.smooth⟩

theorem Subcurve.Seed.under (b : Seed c.toCurve) : Under b.smoothCurve c b.ratio := ⟨b.ratio_pos, b.alg_le, rfl, fun _ _ => rfl, b.K_le, b.K_sup⟩

end GaussianFoundations.Moduli
