import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.ConverseDefs
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.Part01.Main
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Steps.Part07
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.BasePoint
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Towers.RootsOfUnity
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Embedding
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.QuotientsThroughProP
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.PadicPowers

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
variable {p : ℕ} [hp : Fact p.Prime]

theorem false_of_subPadic_of_forall_isPrimitiveRoot {F : Type} [Field F] [CharZero F] (h : IsSubPadic p F) (a : ∀ m, ∃ z : F, IsPrimitiveRoot z (p ^ m)) : False := by
  let K := algebraicClosure ℚ F
  have s : IsSubPadic p K := by
    obtain ⟨L, _, _, fg, ⟨f⟩⟩ := h
    exact ⟨L, _, _, fg, ⟨f.comp (algebraMap K F)⟩⟩
  have : Algebra.IsAlgebraic ℚ K := algebraicClosure.isAlgebraic ℚ F
  have c : Countable K := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ K).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
  obtain ⟨ι, hι⟩ := (emb p (AlgebraicClosure K) K s).2 c
  set M := adjoin ℚ_[p] (Set.range fun c : K => ι (algebraMap K (AlgebraicClosure K) c))
  obtain ⟨z, hz⟩ := a (Module.finrank ℚ_[p] M + 1)
  have p0 := pow_pos hp.out.pos (Module.finrank ℚ_[p] M + 1)
  let y : K := ⟨z, mem_algebraicClosure_iff'.2 ((hz.isIntegral p0).tower_top)⟩
  have hy : IsPrimitiveRoot y (p ^ (Module.finrank ℚ_[p] M + 1)) := IsPrimitiveRoot.of_map_of_injective (f := algebraMap K F) hz (algebraMap K F).injective
  let w : M := ⟨_, subset_adjoin _ _ ⟨y, rfl⟩⟩
  have e := SenTheoryCharts.minpoly_padic_primitiveRoot_eq_cyclotomic (Nat.le_add_left 1 _) (hy.map_of_injective (f := ι.comp (algebraMap K (AlgebraicClosure K))) (RingHom.injective _))
  have l := minpoly.natDegree_le (A := ℚ_[p]) w
  rw [← minpoly.algebraMap_eq (algebraMap M (L0.Qb p)).injective w] at l
  replace l := (congrArg Polynomial.natDegree e).ge.trans l
  rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime_pow_succ hp.out] at l
  have := Nat.lt_pow_self (n := Module.finrank ℚ_[p] M) hp.out.one_lt
  have := Nat.le_mul_of_pos_right (p ^ Module.finrank ℚ_[p] M) (Nat.sub_pos_of_lt hp.out.one_lt)
  omega

theorem cyclotomicCharacter_eq_one_iff {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : Ω ≃+* Ω) : cyclotomicCharacter Ω p s = 1 ↔ ∀ m (z : Ω), z ^ p ^ m = 1 → s z = z := by
  refine ⟨fun h m z e => ?_, fun h => Units.ext (PadicInt.ext_of_toZModPow.1 fun m => ?_)⟩
  · rw [cyclotomicCharacter.spec p s z e, h, Units.val_one, map_one, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ e, pow_one]
  · obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (p ^ m)
    have : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    refine ZMod.val_injective _ (hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ?_)
    rw [← cyclotomicCharacter.spec p s z hz.pow_eq_one, Units.val_one, map_one, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ hz.pow_eq_one, pow_one, h m z hz.pow_eq_one]

theorem infinite_range_cyclotomicCharacter_of_subPadic {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] [CharZero Ω] [IsGalois F Ω] (h : IsSubPadic p F) :
    (Set.range fun s : Ω ≃ₐ[F] Ω => cyclotomicCharacter Ω p s.toRingEquiv).Infinite := fun f => by
  let χ := (cyclotomicCharacter Ω p).comp (MulSemiringAction.toRingAut (Ω ≃ₐ[F] Ω) Ω)
  have : Finite χ.range := f.to_subtype
  let L := fixedField χ.ker
  have : L.fixingSubgroup.FiniteIndex := Subgroup.finiteIndex_of_le (H := χ.ker) fun s m z => z.2 ⟨s, m⟩
  have : FiniteDimensional F L := .of_finrank_pos (by
    rw [finrank_eq_fixingSubgroup_index]; exact Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)
  have : CharZero L := (algebraMap L Ω).charZero
  refine false_of_subPadic_of_forall_isPrimitiveRoot (OpenSubgroupCriterionThirdCase.oneFibre_SF_holds p F L h (fg_top_iff.2 inferInstance)) fun m => ?_
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (p ^ m)
  exact ⟨⟨z, fun s => (cyclotomicCharacter_eq_one_iff _).1 s.2 m z hz.pow_eq_one⟩, .of_map_of_injective (f := algebraMap L Ω) hz (algebraMap L Ω).injective⟩
omit hp

end ProPGrothendieck.MarkedSurfaceGroups
