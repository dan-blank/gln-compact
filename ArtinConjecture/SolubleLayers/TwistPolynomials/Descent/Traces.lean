import ArtinConjecture.SolubleLayers.TwistPolynomials.Basic
import ForMathlib.Compatibility.MemLp
noncomputable section
namespace ArtinSoluble.G.Descent
open MvPowerSeries Finset
set_option linter.unusedSectionVars false
variable {ι ι' R S : Type} [CommRing R] [CommRing S] [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

def logDerivSeries (π : ι' → ι) (c : Finset ι' → R) (i : ι') : MvPowerSeries ι R := slope (fun J => C (c J)) (fun a => X (π a)) {i}

theorem ev_zero' (c : Finset ι → R) : ev c (fun _ => 0) = c ∅ := by
  rw [ev, sum_eq_single ∅] <;> simp +contextual

theorem isUnit_ev (π : ι' → ι) {c : Finset ι' → R} (h : c ∅ = 1) :
    IsUnit (ev (fun J => C (c J)) (fun a => X (π a)) : MvPowerSeries ι R) := by
  rw [isUnit_iff_constantCoeff, map_ev]; simp [ev_zero', h]

theorem map_coeff_logDeriv (f : R →+* S) (π : ι' → ι) {c : Finset ι' → R} (h : c ∅ = 1) (i m) :
    f (coeff m (logDerivSeries π c i)) = coeff m (logDerivSeries π (fun J => f (c J)) i) := by
  rw [← coeff_map, logDerivSeries, map_slope _ (isUnit_ev π h)]; simp [logDerivSeries]

def ind (J : Finset ι) : ι →₀ ℕ := ∑ i ∈ J, .single i 1

@[simp] theorem ind_apply (J : Finset ι) (i) : ind J i = if i ∈ J then 1 else 0 := by
  simp [ind, Finsupp.single_apply]

end ArtinSoluble.G.Descent
