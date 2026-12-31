import GaussianModel.RankTwo.Square.FunctionField.Basic
import GaussianModel.RankTwo.Square.Kernels.Energy
import GaussianModel.MaassForms.RichFields.AmbientField

noncomputable section
namespace RankTwoForms.Square.Factor
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Maass Lin.Sub Filter Topology Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ] {Θ : Integers.Theta L} {Q : Square Θ}
  {P : SubField L} {U V X : L.Sub ι} {φ : Posn → ℝ} {m : ℝ} {t : Posn} {H : ℝ} {S : Set Site} (F : Q.Factor)

variable (c : Cancel F.sites ⊥ (F.T m))

def values (φ : Posn → ℝ) (U : L.Sub ι) (t : Posn) : L.Sub ι := c.down (U ⊔ (F.K (shift t φ)).pow ι)

@[gcongr] theorem values_mono (l : U ≤ V) : F.values c φ U t ≤ F.values c φ V t := c.down_mono (sup_le_sup_right l _)

variable {c}

theorem _root_.RankTwoForms.Square.IsFn.down {A : Posn → L.Sub ι} {E' E} {c : Cancel S E' E} (a : Q.IsFn P A) (n : c.In P.toClass) (e : P E')
    (l : Θ.field ≤ P := by field_le) : Q.IsFn P fun t => c.down (A t) :=
  (IsFn.const n.along).relPreimage (a.sup (.const (Class.pow _ e))).left

variable (p : Profile φ) (e : mass φ = m) (l : m ≤ F.width)
include p e l

end RankTwoForms.Square.Factor
