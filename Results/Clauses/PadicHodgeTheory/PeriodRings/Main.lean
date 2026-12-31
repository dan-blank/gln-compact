import Results.Clauses.PadicHodgeTheory.PeriodRings.OperatorLaws
import Results.Clauses.PadicHodgeTheory.PeriodRings.DividedPowerEnvelope
import Results.Clauses.PadicHodgeTheory.PeriodRings.UniversalThickening
import Results.Clauses.PadicHodgeTheory.PeriodRings.FundamentalExactSequence
import Results.Clauses.PadicHodgeTheory.PeriodRings.LogarithmTranscendental
import Results.Clauses.PadicHodgeTheory.PeriodRings.UnramifiedAlgebraicElements
import Results.Clauses.PadicHodgeTheory.PeriodRings.GaloisInvariants
import Results.Clauses.PadicHodgeTheory.PeriodRings.MonodromyTheorem
import Results.Clauses.PadicHodgeTheory.PeriodRings.DeRhamFunctor
import Results.Clauses.PadicHodgeTheory.PeriodRings.Admissibility
import Results.Clauses.PadicHodgeTheory.PeriodRings.SemistableFullyFaithful
import Results.Clauses.PadicHodgeTheory.PeriodRings.WeakAdmissibility
import Results.Clauses.PadicHodgeTheory.PeriodRings.WeilDeligne


namespace MainClauses.ArithmeticGeometry.Ring

variable (p : ℕ) [Fact p.Prime]

theorem base : Base p :=
  have c := crystalline p (laws p)
  have i := toDR_injective_of_crisToDeRham p c.injective.2
  ⟨words p, laws p, c, i, constants p (words p) (laws p) c i (transcendental p) (unramified p c)⟩

theorem st_deRham : DeRhamAdmissibility p := deRham p (words p) (laws p) (base p).const

theorem st_basis : St_basis p := basis (base p) (st_deRham p) (monodromy p (words p))

theorem rings : Rings := fun p _ =>
  ⟨envelope p, universal p (envelope p), laws p, (base p).cris, (base p).const, regular (base p) (st_deRham p) (monodromy p (words p))⟩

theorem functors : Functors := fun p _ _ K ρ h =>
  have A (n) (K) (ρ : PadicHodge.Γ p → GL (Fin n) (PadicHodge.Qp p)) h := admissibility (base p) (st_deRham p) (monodromy p (words p)) K ρ h
  have F := filtration (base p) (st_basis p) K ρ h (A _ K ρ h)
  ⟨A _ K ρ h, coefficients K ρ, weilDeligne (base p) (st_basis p) A K ρ h, F, fun s =>
    ⟨weaklyAdmissible (base p) (st_basis p) K ρ h (A _ K ρ h) (F ((A _ K ρ h).semistable.2.2.1 s).1) s,
      fullyFaithful (base p) (st_basis p) A K ρ h s⟩⟩

end MainClauses.ArithmeticGeometry.Ring
