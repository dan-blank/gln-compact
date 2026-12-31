import Results.Clauses.GaloisRepresentations.LGroup.Main
import Results.AllFields.LGroups.FunctorialityLHomomorphisms
import Results.AllFields.LGroups.ReciprocityLHomomorphisms
import Results.AllFields.LGroups.ComplexConjugation
import Results.AllFields.LGroups.HodgeTateCocharacter
import Results.AllFields.LGroups.Multipliers
import Results.AllFields.LGroups.Signs
import Results.AllFields.LGroups.AsaiEulerFactors


open MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations in
theorem MainClauses.ArithmeticGeometry.lGroupsMore : Words ∧ LGroupsMainTheorem :=
  have L := lGroups.2
  have H := lHomomorphisms LGroupGaloisRepresentations.algebraic representations transfers_holds
  ⟨words, L, H, adicLHomomorphisms L H, LGroupGaloisRepresentations.conjugation, LGroupGaloisRepresentations.cocharacter L, multipliers L poles_main isobaricReciprocity, signs L, asaiFactors L⟩
