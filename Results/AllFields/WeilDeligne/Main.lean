import Results.AllFields.WeilDeligne.Readings
import Results.AllFields.WeilDeligne.GrothendieckMonodromy
import Results.AllFields.WeilDeligne.Fontaine
import Results.AllFields.WeilDeligne.DefinitionsAgree
import Results.AllFields.WeilDeligne.HodgeTateWeights
import Results.AllFields.WeilDeligne.ComplexConjugation
import Results.AllFields.WeilDeligne.Semisimplification
import Results.AllFields.WeilDeligne.LocalGlobalCompatibility


namespace MainClauses.ArithmeticGeometry.Place

theorem result : Result :=
  have w := st_words st_flat st_grothendieck st_frame reading_holds st_congr st_conj st_fontaine st_inertia
  ⟨w, fun _ _ _ L F _ _ =>
    have c := Join.compatibility st_flat st_frame (fun _ _ _ _ _ _ _ _ h _ _ _ _ _ a c _ _ => Words.weilDeligne_agrees_on_model st_flat st_grothendieck reading_holds st_congr st_fontaine h a c)
      st_inertia st_hodge st_sign st_mixed L F (w F)
    ⟨c, Join.independence F c⟩⟩

end MainClauses.ArithmeticGeometry.Place
