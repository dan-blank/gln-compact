import Functoriality.SmallRank.AutomorphicForms.TemperednessGL2.FromBaseChange
import Functoriality.SmallRank.AutomorphicForms.TemperednessGL2.CentralCharacter
import Functoriality.SmallRank.AutomorphicForms.TemperednessGL2.PrincipalSeriesDatum
import Functoriality.SmallRank.AutomorphicForms.TemperednessGL2.ArchimedeanIdentity
import Functoriality.SmallRank.AutomorphicForms.TemperednessGL2.ArchimedeanFactors
import Functoriality.SmallRank.AutomorphicForms.TemperednessGL2.QuadraticBaseChange
import Functoriality.SmallRank.AutomorphicForms.TemperednessGL2.BiquadraticBaseChange
import Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.MatrixCoefficients
namespace GT.H
theorem mbX' : TotallyRealFunctoriality.MbX := mbX ArchimedeanWhittakerTheory.Coef.coefI
theorem quadratic_baseChange_gl2_totallyComplex : QuadraticBaseChangeGL2Exists := baseChangeOfNiceness_holds nm dat cen (asmNice (asmArch mbX' (asmKey mbX' nm)))
theorem c3twoCoh (h : UnitarySimilitudeShimura.HasCoh) : C3two := c3_coh asmTop quadratic_baseChange_gl2_totallyComplex ArchimedeanWhittakerTheory.Coef.coefI h
end GT.H
