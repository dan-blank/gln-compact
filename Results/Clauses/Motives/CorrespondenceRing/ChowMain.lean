import Results.Clauses.Motives.Correspondences.ChowMain
import Results.Clauses.Motives.CorrespondenceRing.ChowLiftingProjectors
import Results.Clauses.Motives.ChowCorrespondences.Examples
import Results.Clauses.Motives.ChowCohomology.FiniteEtaleGysin
import Results.Clauses.Motives.TraceMap.Product
import Results.Clauses.Motives.TraceMap.LinearSectionClass
import Results.Clauses.Motives.Chow.DivisorProduct
import Results.Clauses.Motives.ChowCorrespondences.Composition
import Results.Clauses.Motives.Correspondences.GaloisOrbits
import Results.Clauses.Motives.ChowCorrespondences.GaloisDescent


namespace MainClauses.ArithmeticGeometry.Chow

open Leaves

theorem Leaves.product : St_product := st_product st_cup st_maps graph proj st_degreeAt space prime degree

theorem Leaves.cap : St_cap := st_cap st_cup st_maps (st_section st_cup st_maps proj st_degreeAt st_sheets space generic prime) hyper

theorem composition : Composition := composition_of st_sheets commute (st_compose st_cup st_sheets hyper prime natural duality split Leaves.product Leaves.cap)
  (st_descent st_cup st_sheets prime natural duality (st_orbit st_maps st_sheets st_dimension))

theorem ringResult : RingResult :=
  ⟨result, examples_of (st_finiteEtale st_cup st_sheets hyper prime duality proj st_degreeAt graph), composition, polynomials_of result composition, lifting_of result composition⟩

end MainClauses.ArithmeticGeometry.Chow
