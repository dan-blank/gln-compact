import Results.AllFields.LanglandsGroupUniqueness.Splittings
import Results.AllFields.LanglandsGroupUniqueness.CompactFactorIsogeny
import Results.AllFields.LanglandsGroupUniqueness.Quotient
import Results.AllFields.LanglandsGroupUniqueness.FrobeniusClassesCriterion
import Results.AllFields.LanglandsGroupUniqueness.MapsToWeilGroup


namespace SectionsAndComplements.Close.Gr
open Two

theorem uniqueness : Uniqueness := uniqueness_of s_split s_isogenous (s_maps s_quotient frobeniusClasses_criterion)

end SectionsAndComplements.Close.Gr
