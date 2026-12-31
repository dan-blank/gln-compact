import ArtinConjecture.GaloisFields.TraceFormula.SpectralCutoff.Reduction
import ArtinConjecture.GaloisFields.TraceFormula.SpectralCutoff.Cutoff
import ArtinConjecture.GaloisFields.TraceFormula.SpectralCutoff.Finiteness
import ArtinConjecture.GaloisFields.TraceFormula.SpectralCutoff.ExceptionalSetDensity
import ArtinConjecture.GaloisFields.LFunctions.QuotientEstimates.MeanValue
import ArtinConjecture.GaloisFields.LFunctions.QuotientEstimates.Continuity
set_option autoImplicit false

theorem ArtinGalois.AutomorphicHeckeAnalysis.Fz.j_holds : ArtinGalois.AutomorphicHeckeAnalysis.Fz.J := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Fz.J
  exact fun pS pC => ArtinGaloisProofs.a12_fin5z.nFin5Z_of pC pS

theorem ArtinGalois.AutomorphicHeckeAnalysis.Fz.spectral_cutoff_holds : ArtinGalois.AutomorphicHeckeAnalysis.Fz.PartsDef40 := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Fz.PartsDef40
  exact ArtinGaloisProofs.a12_fin5z.pCut_of ArtinGaloisProofs.a12_fin5z.qBad ArtinGalois.AutomorphicHeckeAnalysis.QuotientContinuityMean.qMean_holds ArtinGalois.AutomorphicHeckeAnalysis.QuotientContinuityMean.qCont_holds ArtinGaloisProofs.a12_fin5z.qFin
