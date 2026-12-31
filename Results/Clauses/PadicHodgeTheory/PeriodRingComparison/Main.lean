import Results.Clauses.PadicHodgeTheory.PeriodRings.Main
import Results.Clauses.PadicHodgeTheory.PeriodRingComparison.ImagesInDeRham
import Results.Clauses.PadicHodgeTheory.PeriodRingComparison.CommonEmbedding
import Results.Clauses.PadicHodgeTheory.PeriodRingComparison.InvariantsAgree
import Results.Clauses.PadicHodgeTheory.PeriodRingComparison.WeilDeligneComparison


namespace MainClauses.ArithmeticGeometry.Ring

theorem periodRingsComparison_holds : PeriodRingsComparison := fun ℓ _ =>
  let ⟨v, f, j, α, β, tie, images, sandwich, _⟩ := exists_isPeriodRingIdentification (base ℓ) (transcendental ℓ)
  ⟨gaussRing ℓ, v, f, j, α, β, tie, images, sandwich, sameInvariants (base ℓ) (st_deRham ℓ) (fun n K ρ h => (functors ℓ n K ρ h).1) sandwich⟩

theorem wordsAgree : FontaineDefinitionsAgree := fontaineDefinitionsAgree_of_comparison base periodRingsComparison_holds functors

end MainClauses.ArithmeticGeometry.Ring
