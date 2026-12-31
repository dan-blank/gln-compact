import GaussianModel.QuaternionForms.ModularCurves.ModularFunctions.LevelOne
import GaussianModel.QuaternionForms.ModularCurves.QSeries.DividedDerivatives

noncomputable section
namespace QuaternionForms.Modular
open HahnSeries MulAction Finset Filter
open scoped MatrixGroups NNReal Nat

def Fn.translates (f : Fn) : Finset Fn := f.finite_orbit.toFinset

theorem Fn.mem_translates {f g : Fn} : g ∈ f.translates ↔ ∃ γ : SL(2, ℤ), γ • f = g := Set.Finite.mem_toFinset _

@[to_additive] theorem Fn.prod_translates {M : Type*} [CommMonoid M] (f : Fn) (u : Fn → M) (γ : SL(2, ℤ)) :
    ∏ g ∈ f.translates, u (γ • g) = ∏ g ∈ f.translates, u g :=
  prod_equiv (toPerm γ) (fun g => by simp only [Fn.translates, Set.Finite.mem_toFinset, toPerm_apply, ← orbit_eq_iff, orbit_smul]) fun _ _ => rfl

theorem exAt_x_cube (γ) : exAt γ weberGammaTwo ^ 3 = jSer := by rw [← map_pow, x_cube, exAt_j]

theorem exAt_y_square (γ) : exAt γ weberGammaThree ^ 2 = jSer - 1728 := by rw [← map_pow, y_square, map_sub, exAt_j, map_ofNat]

theorem der_of_pow {z : Ser} {e c : ℕ} (h : z ^ e = jSer - c) : der jSer = e * z ^ (e - 1) * der z := by
  simpa [h, Polynomial.derivative_X_pow] using der_eval (.X ^ e + c) z

theorem der_x (γ) : der jSer = 3 * exAt γ weberGammaTwo ^ 2 * der (exAt γ weberGammaTwo) := der_of_pow (e := 3) (c := 0) (by simp [exAt_x_cube])

theorem der_y (γ) : der jSer = 2 * exAt γ weberGammaThree * der (exAt γ weberGammaThree) := by simpa using der_of_pow (c := 1728) (exAt_y_square γ)

end QuaternionForms.Modular
