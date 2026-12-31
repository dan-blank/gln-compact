import ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.AnnihilationStatement
import Functoriality.SmallRank.GroupTheory.ArithmeticGroups.ReductionTheoryPGL2
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Pointwise Topology
open NumberField
noncomputable section
namespace ArtinAllFieldsLemmas.HeckeInducedModuleConv
open ArtinAllFieldsProofs.P3_11

variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ}

theorem gl_ext {g g' : ArithmeticGroupCohomology.GLa E N} (h : ∀ w : AdelicSymplecticBasics.Pl E, ArithmeticGroupCohomology.localComponentGL w g = ArithmeticGroupCohomology.localComponentGL w g') : g = g' :=
  Units.ext (Matrix.ext fun a b => AutomorphicRepresentationsGL.ext_ev fun w =>
    congrArg (fun x : GL (Fin N) (AdelicSymplecticBasics.Fv E w) => x.val a b) (h w))

theorem cmp_loc (w : AdelicSymplecticBasics.Pl E) (x : GL (Fin N) (AdelicSymplecticBasics.Fv E w)) : ArithmeticGroupCohomology.localComponentGL w (ArithmeticGroupCohomology.localToAdelicGL w x) = x :=
  Units.ext (Matrix.ext fun _ _ => AutomorphicRepresentationsGL.ev_update_self _ _ _)

theorem cmp_loc_ne {w w' : AdelicSymplecticBasics.Pl E} (h : w' ≠ w) (x : GL (Fin N) (AdelicSymplecticBasics.Fv E w)) :
    ArithmeticGroupCohomology.localComponentGL w' (ArithmeticGroupCohomology.localToAdelicGL w x) = 1 :=
  Units.ext (Matrix.ext fun a b => (AutomorphicRepresentationsGL.ev_update_ne h _ _).trans (by
    simp [Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev w')]))

theorem fin_over (p : ℕ) (hp : p ≠ 0) : {v : AdelicSymplecticBasics.Pl E | (p : 𝓞 E) ∈ v.asIdeal}.Finite := by
  have h0 : Ideal.span {(p : 𝓞 E)} ≠ 0 := by simpa using hp
  refine (Ideal.finite_factors h0).subset fun v hv => ?_
  exact Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hv)

theorem exists_part (g : ArithmeticGroupCohomology.GLa E N) (s : Finset (AdelicSymplecticBasics.Pl E)) :
    ∃ a : ArithmeticGroupCohomology.GLa E N, (∀ w ∈ s, ArithmeticGroupCohomology.localComponentGL w a = ArithmeticGroupCohomology.localComponentGL w g) ∧ ∀ w, w ∉ s → ArithmeticGroupCohomology.localComponentGL w a = 1 := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨1, by simp, fun w _ => map_one _⟩
  | insert v s hv ih =>
    obtain ⟨a, ha, ha'⟩ := ih
    refine ⟨a * ArithmeticGroupCohomology.localToAdelicGL v (ArithmeticGroupCohomology.localComponentGL v g), fun w hw => ?_, fun w hw => ?_⟩
    · rcases Finset.mem_insert.1 hw with h | h
      · subst h; rw [map_mul, ha' _ hv, cmp_loc, one_mul]
      · have : w ≠ v := fun e => hv (e ▸ h)
        rw [map_mul, ha _ h, cmp_loc_ne this, mul_one]
    · rw [Finset.mem_insert, not_or] at hw
      rw [map_mul, ha' _ hw.2, cmp_loc_ne hw.1, mul_one]

theorem exists_split (p : ℕ) (hp : p ≠ 0) (g : ArithmeticGroupCohomology.GLa E N) :
    ∃ a : ArithmeticGroupCohomology.GLa E N, (∀ w : AdelicSymplecticBasics.Pl E, (p : 𝓞 E) ∈ w.asIdeal → ArithmeticGroupCohomology.localComponentGL w a = ArithmeticGroupCohomology.localComponentGL w g) ∧
      ∀ w : AdelicSymplecticBasics.Pl E, (p : 𝓞 E) ∉ w.asIdeal → ArithmeticGroupCohomology.localComponentGL w a = 1 := by
  obtain ⟨a, ha, ha'⟩ := exists_part g (fin_over (E := E) p hp).toFinset
  exact ⟨a, fun w hw => ha w (by simpa using hw), fun w hw => ha' w (by simpa using hw)⟩

theorem comm_of (p : ℕ) {a h : ArithmeticGroupCohomology.GLa E N} (ha : ∀ w : AdelicSymplecticBasics.Pl E, (p : 𝓞 E) ∉ w.asIdeal → ArithmeticGroupCohomology.localComponentGL w a = 1)
    (hh : ∀ w : AdelicSymplecticBasics.Pl E, (p : 𝓞 E) ∈ w.asIdeal → ArithmeticGroupCohomology.localComponentGL w h = 1) : a * h = h * a := by
  refine gl_ext fun w => ?_
  by_cases hw : (p : 𝓞 E) ∈ w.asIdeal
  · simp [hh w hw]
  · simp [ha w hw]

end ArtinAllFieldsLemmas.HeckeInducedModuleConv
