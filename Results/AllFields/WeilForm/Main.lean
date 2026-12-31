import Results.AllFields.WeilForm.Norm
import Results.AllFields.WeilForm.LocalMapsUnique
import Results.AllFields.WeilForm.LocalWeilGroups
import Results.AllFields.WeilForm.ConjugateCharacters
import Results.AllFields.WeilForm.ContinuousRepresentations
import Results.AllFields.WeilForm.LanglandsToWeilGroup
import Results.AllFields.WeilForm.HeckeCharacterValues
import Results.AllFields.WeilForm.IrreducibleCharacters
import Results.AllFields.WeilForm.Parameters
import Results.AllFields.WeilForm.GrandRiemann
import Results.AllFields.WeilForm.NormTwists
import Results.AllFields.WeilForm.ComplexLifts
import Results.AllFields.WeilForm.GlobalParameter
import Results.Clauses.AutomorphicForms.LanglandsParameters.Main
import Results.Clauses.LFunctions.GrandRiemannHypothesis.Main
import Results.Clauses.LFunctions.LanglandsLifts.Main
import Results.Clauses.AutomorphicForms.Functoriality.Main
import Results.Clauses.GaloisRepresentations.LGroup.DescentMain


namespace SectionsAndComplements.Close.WeilForm
open MainClauses.ArithmeticGeometry

theorem inputs : Inputs :=
  have n := GeneralLinearForms.MainStatements₂.theorem_and_complements_of_transfers Collection.Top.transfers
  ⟨n.1, n.2, langlandsGroupDefinitionsAgree_holds, globalCorrespondence, grand_riemann_hypothesis_holds, transfers_holds, grand_riemann_langlands_lFunctions_holds, poles_main.2.1, exactLifts.2.2.2.2.2.2.1, descents.2.2.2.2.2.2⟩

theorem result : Result :=
  have H := inputs
  have N := s_norm H
  have S := s_same H
  have T := langlandsGroupOverWeilGroup_of_inputs H (s_values H) S
  have P := places H T N S
  have K := s_core H P S (s_conj H)
  have G := grandRiemann H T K
  ⟨P, T, G, complexLifts H N (s_pieces H N) K (s_twist N) G, globalParameters N (s_pieces H N) s_irreducible K (s_twist N)⟩

end SectionsAndComplements.Close.WeilForm
