import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part06
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part11
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part57

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open IntermediateField ProPGrothendieck.CurveTowers.R ProPGrothendieck.AbsoluteGenusZero AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.CurveTowers.O (exists_algebraic_norm_sub_lt_norm norm_p_padicComplex_eq_inv)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (Qb p)}
theorem norm_p_Qb_eq_inv : ‖(p : Qb p)‖ = (p : ℝ)⁻¹ := by
  rw [← norm_p_padicComplex_eq_inv (p := p), ← PadicComplex.norm_extends, PadicComplex.coe_eq, map_natCast]
end
end ProPGrothendieck.CurveTowers.A.P
