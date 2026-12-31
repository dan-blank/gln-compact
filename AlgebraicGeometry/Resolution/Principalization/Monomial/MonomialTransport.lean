import Mathlib
import AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import AlgebraicGeometry.Resolution.Derivations.OrderComap
import AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialGeom
import AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialKey
import AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialLocal
import AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialSmoothCompare
import AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace MonomialStep

theorem TransportPackage.of_flat (hGeom : MonomialGeomInputs.{u}) (T : MarkedTriple.{u})
    (hT : T.Valid) (Y : Scheme.{u}) (k' : Type u) [Field k']
    (q : Y ⟶ Spec (CommRingCat.of k')) (g : Y ⟶ T.scheme) [AlgebraicGeometry.Flat g]
    (hT' : (T.pullbackGen Y k' q g).Valid)
    (hord : ∀ (A : T.scheme.IdealSheafData) (y : ↥Y), orderAt (A.comap g) y = orderAt A (g y)) :
    TransportPackage T Y k' q g := by
  refine ⟨?_, ?_, ?_, hord⟩
  · exact fun J 𝒞 h𝒞 hop => hGeom.flat_comap_center T hT Y k' q g hT' J 𝒞 h𝒞 hop
  · exact fun J => hGeom.flat_components_down T hT Y k' q g hT' J
  · exact fun J => hGeom.flat_components_up T hT Y k' q g hT' J

end MonomialStep

end Hironaka

end
