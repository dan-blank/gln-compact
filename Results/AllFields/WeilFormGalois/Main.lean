import Results.AllFields.WeilFormLifts.Main
import Results.AllFields.WeilFormGalois.AdicCharacters
import Results.AllFields.WeilFormGalois.WeilGroupKernel
import Results.AllFields.WeilFormGalois.AdicRealisation
import Results.AllFields.WeilFormGalois.ReciprocityFunctoriality


namespace SectionsAndComplements.Close.Gr

theorem resultAdic : ResultAdic := adic_of result s_alg s_dense (s_realise places s_alg s_adic s_kernel)

end SectionsAndComplements.Close.Gr
