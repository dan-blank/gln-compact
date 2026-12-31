import AnabelianGeometry.ReciprocityLaw.Layers.RiemannExistenceFunctionFields
import AnabelianGeometry.PadicSection.Composition
import AnabelianGeometry.PadicSection.MiddleConvolution.Main
import AnabelianGeometry.PadicSection.MiddleConvolution.RiemannRoch
import AnabelianGeometry.PadicSection.EigenvalueCount.Main
import AnabelianGeometry.PadicSection.Excision.Main
import AnabelianGeometry.PadicSection.HodgeTateForms.Main
import AnabelianGeometry.PadicSection.Index.Main
import AnabelianGeometry.PadicSection.RationalPoint.Main


namespace MainClauses.AnabelianReciprocity.PadicSection

theorem goodReductionForm : GoodReductionForm :=
  goodReductionForm_of_steps resolutionStep excisionStep
    (middleConvolutionStep Convolution.riemannRoch Convolution.canonicalDegree
      AnabelianReciprocityLaw.section_riemannExistence)
    lichtenbaumStep stixStep countStep pointStep

end MainClauses.AnabelianReciprocity.PadicSection
