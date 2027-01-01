import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups
import AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part02
import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.NonabelianProPQuotient
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.NonabelianOpenSubgroups
import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.ConstantsQuadraticExtension
import AnabelianGeometry.ProPGrothendieckConjecture.FreeQuotientExamples.PuncturedLine
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.LargestQuotientMain

noncomputable section
namespace ProPGrothendieck.ProSigmaFreeGroups
open IntermediateField
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
theorem normal_map_unramifiedKernel (M : IntermediateField K Ω) (D P) : ((NuS M D P).map (Ge M).subtype).Normal := ⟨by
  rintro _ ⟨x, m, rfl⟩ s
  have := Ge_normal₃ M
  rw [klE] at m ⊢
  exact ⟨_, klA (MulAut.conjNormal s).toMonoidHom (((continuous_subtype_val.const_mul s).mul_const s⁻¹).subtype_mk _) (fun t => klS s rfl) m, rfl⟩⟩
theorem finite_placesOverZeroOneInfinity [CharZero K] [IsAlgClosed Ω] {L : IntermediateField K Ω} {C} (cv : Cv L C) {x : L} (n : Transcendental K x) : (PlacesOverZeroOneInfinity L x).Finite := by
  replace n : Transcendental K x.1 := fun a => n (isAlgebraic_iff.2 a)
  have := cv.2.2.2.1
  have := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem ((klT (L := L)).symm.trans cv.2.1) _ (mem_adjoin_simple_self K _) n).2
  have s : ∀ {P : ValuationSubring K⟮x.1⟯ → Prop}, (∃! V, P V) → {V | P V}.Finite := fun h => Set.Subsingleton.finite fun _ u _ => h.unique u
  have g := fun c => s (existsUnique_place_at_natCast n rfl (u := AdjoinSimple.gen K x.1) rfl c)
  refine (klF (adjoin_simple_le_iff.2 x.2) cv.1 (((g 0).union (g 1)).union (s (existsUnique_place_at_natCast (mt IsAlgebraic.inv_iff.1 n) (le_antisymm (adjoin_simple_le_iff.2 (by
    simpa using inv_mem (mem_adjoin_simple_self K x.1⁻¹))) (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self K x.1)))) (u := (AdjoinSimple.gen K x.1)⁻¹) rfl 0)))).subset fun W ⟨a, b⟩ => by_contra fun o => b ?_
  have c : ∀ c, algebraMap K K⟮x.1⟯ c ∈ W.comap (inclusion (adjoin_simple_le_iff.2 x.2) : _ →+* L) := a
  simp only [Set.mem_setOf_eq, Set.mem_union, c, implies_true, true_and, not_or, not_not, Nat.cast_zero, sub_zero, inv_inv, Nat.cast_one] at o
  have v : ∀ y : L, Transcendental K y.1 → y ∈ W → y⁻¹ ∈ W → W.valuation y = 1 := fun y t u w => ((W.valuation_le_one_iff y).2 u).eq_of_not_lt fun l =>
    ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).1 l).elim (fun e => t (by rw [e]; exact isAlgebraic_zero)) (· w)
  exact ⟨v x n o.2 o.1.1, v (x - 1) (fun a => n (by simpa using a.add isAlgebraic_one)) (sub_mem o.2 (one_mem _)) o.1.2⟩
end ProPGrothendieck.ProSigmaFreeGroups
