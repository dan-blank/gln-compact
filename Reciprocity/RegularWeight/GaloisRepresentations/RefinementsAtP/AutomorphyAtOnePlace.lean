import Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.SteinbergForms
section

open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula

theorem SemistableCompatibility.autB_of_localGlobalIwahoriDefinite : NonPolarizableAndCovers.CuspFormPointExists → SemistableCompatibility.T.LocalGlobalIwahoriDefinite → SemistableCompatibility.T.IwahoriCuspFormGaloisRep := by
  intro hD hL k _ _ p _ ι n P a r w v lo hi hn hG hC hS hA hw hdeg hfix ha
  obtain ⟨l, D, S, Y, α, hla, hP, -, -, hpt⟩ := hD k p ι n P a r {w} hG hC hS hA (by
    intro w' hw'
    rw [Finset.mem_singleton] at hw'
    subst hw'
    refine ⟨hw, ?_, hfix⟩
    rw [Finset.mem_singleton]
    exact hG.spl w' hw)
  obtain ⟨hsst, hbox, -⟩ := hL k p ι n l D S {w} Y _ α r w v hn hG hdeg hP (Finset.mem_singleton_self w) hpt
  refine ⟨hsst, ?_⟩
  obtain ⟨M, hM, hMb⟩ := hbox
  refine ⟨M, hM, fun j hj x hx => ?_⟩
  have hx' := hMb j hj x hx
  rw [hla] at hx'
  have h1 := ha (NonPolarizableAndCovers.emb ι k j) (Fin.last n)
  have h2 := ha (NonPolarizableAndCovers.emb ι k j) 0
  constructor <;> omega
end
