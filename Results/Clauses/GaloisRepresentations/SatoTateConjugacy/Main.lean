import Results.Clauses.GaloisRepresentations.SatoTateConjugacy.Assembly
import Results.Clauses.GaloisRepresentations.SatoTateConjugacy.IsomorphismModuloCentre
import Results.Clauses.GaloisRepresentations.SatoTateConjugacy.HilbertNinetyComponents
import Results.Clauses.GaloisRepresentations.SatoTateConjugacy.CentralQuotient
import Results.Clauses.GaloisRepresentations.SatoTateConjugacy.ImageCondition
import Results.Clauses.GaloisRepresentations.SatoTateConjugacy.RigidImageCases
import Results.Clauses.GaloisRepresentations.SatoTateConjugacy.OpenSubgroupRestriction
import Results.Clauses.GaloisRepresentations.SatoTateConjugacy.ExtendConjugation
import Results.Clauses.GaloisRepresentations.SatoTateGroups.EquidistributionSurjective
import Results.Clauses.GaloisRepresentations.SatoTateGroups.DirectSums
import Results.Clauses.GaloisRepresentations.SatoTateConjugacy.FiniteQuotient
import Results.Clauses.GaloisRepresentations.SatoTateConjugacy.MotivicAtInfinity
import Results.Clauses.GaloisRepresentations.SatoTateConjugacy.AlgebraicIsobaricRealisation
import Results.Clauses.GaloisRepresentations.SatoTateConjugacy.WeilPurity
import Results.Clauses.GaloisRepresentations.SatoTateConjugacy.AlgebraicHeckeCharacters
import Results.Clauses.GaloisRepresentations.SatoTateConjugacy.InducedRestriction
import Results.Clauses.GaloisRepresentations.SatoTateConjugacy.ImaginaryQuadraticFields
import Results.Clauses.GaloisRepresentations.SatoTateConjugacy.IdentityComponentCharacters
import Results.Clauses.GaloisRepresentations.SatoTateConjugacy.FixingSubgroup
import Results.Clauses.GaloisRepresentations.SatoTateConjugacy.TorusCharacterBasis
import Results.Clauses.GaloisRepresentations.SatoTateConjugacy.CompactLanglandsGroup
import Results.Clauses.GaloisRepresentations.SatoTateConjugacy.HilbertNinetyIdeleClasses
import Results.Clauses.GaloisRepresentations.SatoTateGroups.AlgebraicSubgroup


namespace MainClauses.ArithmeticGeometry.Name

theorem whole : Whole := ⟨result, fun D h k _ => ⟨s_cases D k (heads h k),
  conjugate (s_carry s_tw (s_whole s_abel (s_cover s_hilbert) s_cond)) (s_motivic s_exists) s_realise (s_blocks s_generic)
    (s_torus s_generic s_make s_induce (s_blocks s_generic) (s_types s_generic s_field (s_fibre s_generic) (s_weil s_realise)) (s_fixed s_generic s_field (s_fibre s_generic)))
    (s_tate s_generic s_quadratic s_finite (exists_compact_langlands_group (fun _ h k _ => heads h k) s_make)) s_plus (s_down s_generic s_dense s_near s_fill) (fun k _ => heads h k) k⟩⟩

end MainClauses.ArithmeticGeometry.Name
