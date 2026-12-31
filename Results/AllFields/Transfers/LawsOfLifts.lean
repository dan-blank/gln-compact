import Results.AllFields.LHomomorphisms.TransferFinitePlaces
import Results.AllFields.LHomomorphisms.TransferInfinitePlaces
import Results.AllFields.LGroups.HodgeTateCocharacter02
import Results.AllFields.Transfers.Existence
import Results.AllFields.Transfers.SatakeElements
import Results.AllFields.LHomomorphisms.Examples02
import Results.AllFields.LHomomorphisms.BlockDiagonalEmbeddings
import Results.AllFields.Transfers.Twists
import Results.AllFields.Transfers.TensorInductionAsaiLifts
import Results.AllFields.Transfers.OperationsAlongModels
import Results.AllFields.LawsOfLifts.LGroupLifts
import Results.AllFields.Transfers.MultipliersSigns
import Results.AllFields.Transfers.ReciprocityOperations
import Results.AllFields.WeilDeligneOperations.TensorOperations
import Results.AllFields.WeilDeligneOperations.RestrictionInduction
import Results.AllFields.WeilDeligne.GrothendieckDeligne
import Results.AllFields.Transfers.Sums
import Results.AllFields.LGroups.AttachedRepresentations


theorem SectionsAndComplements.Close.Gq.laws : Result :=
  have core := core_of st_coreFin st_coreInf
  have ch := a_charts core
  have ta := a_transfersA core
  have mo := a_models ch
  have eb := a_examplesB a_criterion ch ta
  glue a_twists a_sums (a_tensor mo) (a_signs mo) (a_pairs mo) (local_of a_localA a_localB) mo ch a_criterion ta (a_transfersB a_criterion ch ta)
    (examples_of (a_examplesA a_criterion ch ta) eb) (a_lawsA ch mo) (a_lawsB ch) (a_attachedA a_criterion ta eb) a_attachedB a_attachedC
