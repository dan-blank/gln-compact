import AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.CrossRatios
import AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction

noncomputable section
namespace ProPGrothendieck.MarkedLine
open CurvesBelowTowersStatements
theorem cyclotomic_eq_one_of_mem_geometricGalois (p : ℕ) [Fact p.Prime] {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {F : IntermediateField K Ω} {s : Ω ≃ₐ[F] Ω} (h : s ∈ Ge F) : ck p s = 1 := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  rw [ck, CurvesBelowTowersStatements.chi_eq p (algebraMap (algebraicClosure K Ω) Ω) 1 s.toRingEquiv fun y => ((mem_Ge_iff_fixes_algebraic F s).1 h _ (mem_algebraicClosure_iff.1 y.2)).symm, map_one, Units.val_one]
end ProPGrothendieck.MarkedLine
