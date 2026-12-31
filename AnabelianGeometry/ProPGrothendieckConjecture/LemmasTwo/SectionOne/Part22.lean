import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.OpenSubgroupFixedField.InertiaConjugation
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.LocallyConstantModule

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open ProPGrothendieck.CuspidalExtension Module Multiplicative Filter Topology Function
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
theorem conj_ofAdd_eq_ofAdd_mul_of_one {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (a b : Multiplicative ℤ_[p] →ₜ* G) (g : G) (u : ℤ_[p])
    (h : g * a (ofAdd 1) * g⁻¹ = b (ofAdd u)) (t : ℤ_[p]) : g * a (ofAdd t) * g⁻¹ = b (ofAdd (u * t)) := by
  refine PadicInt.denseRange_natCast.induction_on t (isClosed_eq ((continuous_const.mul (a.continuous.comp continuous_ofAdd)).mul continuous_const)
    (b.continuous.comp (continuous_ofAdd.comp (continuous_const_mul u)))) fun n => ?_
  rw [mul_comm u, ← nsmul_eq_mul, ← nsmul_one, ofAdd_nsmul, ofAdd_nsmul, map_pow, map_pow, ← conj_pow, h]
end ProPGrothendieck.MotivicMarkedExtensions
