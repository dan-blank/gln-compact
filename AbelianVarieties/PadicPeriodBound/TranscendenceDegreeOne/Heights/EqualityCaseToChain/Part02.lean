import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.EqualityCaseToChain
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreFamily.PairsTranscendenceDegree
import AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionTower.Main
import AbelianVarieties.MumfordTate.TateForms.Families.TowerSizes.Main
import AbelianVarieties.MumfordTate.TateForms.Assembly.AbelianFamily.ArithmeticLemmas

open Filter Topology Matrix NumberField
noncomputable section
namespace TranscendenceDegreeOne.E
open MumfordTateTateForms MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw

theorem valuesAtPointStatement_holds : ValuesAtPointStatement := by
  intro K₀ n g l _ Φ K f le fd _ p _ io z x hz _ ⟨hg, hx, ⟨hc, _⟩, td⟩
  have h : Std Φ K l := ⟨f, le, fd⟩
  obtain ⟨φ, hφ⟩ := val_reg h io hz hg hx
  have hy : ∀ i, φ ⟨_, pol_le (coordinate_mem_polynomialSubring i)⟩ = x i := fun i => (hφ _).1.trans (value_extendZero_coordinate f io hz x i)
  refine ⟨?_, fun i => hy i ▸ (hφ _).2.1, ?_, φ, fun u => ⟨(hφ u).2.1, (hφ u).1, fun y e => ?_, fun i e => ?_⟩, le_antisymm ?_ ?_,
    fun N X => (val_hom h X io hz hg hx).imp fun _ a u => (a u).1⟩
  · by_contra! a
    rw [trdeg_eq_trdeg_adjoin_range_of_near h hz hg hx le_rfl] at td
    have := IntermediateField.isAlgebraic_adjoin (K := ℚ) (S := Set.range x) (by rintro _ ⟨i, rfl⟩; exact (not_not.1 (a i)).isIntegral)
    rw [trdeg_eq_zero] at td
    exact td rfl
  · let b := Module.finBasis ℚ K
    let k₀ := IntermediateField.adjoin ℚ_[p] (Set.range fun i => io (b i))
    have fin : FiniteDimensional ℚ_[p] k₀ := IntermediateField.finiteDimensional_adjoin (by
      rintro _ ⟨i, rfl⟩
      exact ((Algebra.IsIntegral.isIntegral (R := ℚ) (b i)).map (io.comp (algebraMap K ℂ)).toRatAlgHom).tower_top)
    have m : ∀ y ∈ K, io y ∈ k₀ := fun y a => by
      have : io y = (io.comp (algebraMap K ℂ)).toRatAlgHom (∑ i, b.repr ⟨y, a⟩ i • b i) := by rw [b.sum_repr]; rfl
      rw [this, map_sum]
      refine sum_mem fun i _ => ?_
      rw [Rat.smul_def, map_mul, map_ratCast]
      exact mul_mem (SubfieldClass.ratCast_mem _ _) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
    have : FiniteDimensional ℚ_[p] (Subalgebra.toSubmodule k₀.toSubalgebra) := fin
    exact ⟨k₀, fin, m, fun i => closure_minimal (t := (Subalgebra.toSubmodule k₀.toSubalgebra : Set _)) (by rintro _ ⟨y, a, rfl⟩; exact m y a)
      (Submodule.closed_of_finiteDimensional _) (hc i)⟩
  · rw [(hφ u).1, e]; exact val_cst f io hz x _
  · rw [(hφ u).1, e]; exact value_extendZero_coordinate f io hz x _
  · exact IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨u, rfl⟩; exact (hφ u).2.2)
  · refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ (rfl | ⟨y, a, rfl⟩ | ⟨i, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ ⟨⟨_, a_mem⟩, (hφ _).1.trans (val_res f io hz x _)⟩
    · have al : IsAlgebraic ℤ y := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2
        (IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (⟨y, a⟩ : K)))
      obtain ⟨m, m0, hm⟩ := al.exists_integral_multiple
      have o : m • y ∈ IntegersAwayFrom₂ K 1 := mem_localizedIntegers_one_iff.2 ⟨zsmul_mem a m, hm⟩
      have e : io y = φ ⟨_, pol_le (cst_pol o)⟩ / m := by
        rw [(hφ _).1, val_cst f io hz, zsmul_eq_mul, map_mul, map_intCast, mul_div_cancel_left₀ _ (Int.cast_ne_zero.2 m0)]
      exact e ▸ div_mem (IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩) (intCast_mem _ _)
    · exact IntermediateField.subset_adjoin _ _ ⟨_, hy i⟩

variable {K₀ : IntermediateField ℚ ℂ} {n g l k : ℕ} [Fact l.Prime] {Φ : Raw K₀ n g} {K K' : IntermediateField ℚ ℂ}
end TranscendenceDegreeOne.E
