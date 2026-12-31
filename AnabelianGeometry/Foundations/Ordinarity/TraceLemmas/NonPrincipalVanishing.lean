import AnabelianGeometry.Foundations.Ordinarity.TraceFormula.Statements

universe u

namespace PadicSections
namespace O
open PadicSections.B

namespace RiemannRochSpaceVanishing

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

private theorem deg_add (D E : HDiv k F) : (D + E).deg = D.deg + E.deg := (degHom k F).map_add D E

private theorem deg_sub (D E : HDiv k F) : (D - E).deg = D.deg - E.deg := (degHom k F).map_sub D E

private theorem deg_single (V : HPlace k F) : HDiv.deg (Finsupp.single V (1 : ℤ)) = V.deg := by
  simp [HDiv.deg, Finsupp.sum_single_index]

end RiemannRochSpaceVanishing

end O
end PadicSections
