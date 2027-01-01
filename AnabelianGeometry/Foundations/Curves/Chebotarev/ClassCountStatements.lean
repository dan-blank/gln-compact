import AnabelianGeometry.Foundations.Curves.Chebotarev.Defs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.ZetaFunction.Norm

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldChebotarev

def PowerClassCountsInvariantDegree (X : Type) (τ : Equiv.Perm X) (Q g : ℕ) (h : ℕ → ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → 1 ≤ h r ∧ ∀ n : ℕ, 2 * g ≤ n + 1 →
    (∃ D : X →₀ ℤ, AbsoluteGrothendieck.ClassGroupPTorsion.Inv (τ ^ r) D ∧ AbsoluteGrothendieck.ClassGroupPTorsion.dg D = n) →
    ((AbsoluteGrothendieck.ClassGroupPTorsion.Eff (τ ^ r) n).ncard : ℤ) * ((Q : ℤ) ^ r - 1) = (h r : ℤ) * (((Q : ℤ) ^ r) ^ (n + 1 - g) - 1)

def DegreeOneDivisorOfCounts : Prop :=
  ∀ (X : Type) (τ : Equiv.Perm X) (Q g : ℕ) (h : ℕ → ℕ), 2 ≤ Q → FinFix X τ →
    (∃ x : X, ∃ m : ℕ, 1 ≤ m ∧ (τ ^ m) x = x) → PowerClassCountsInvariantDegree X τ Q g h →
    ∃ D : X →₀ ℤ, AbsoluteGrothendieck.ClassGroupPTorsion.Inv τ D ∧ AbsoluteGrothendieck.ClassGroupPTorsion.dg D = 1

theorem hCls_of_invariant_degree_one_divisor {X : Type} {τ : Equiv.Perm X} {Q g : ℕ} {h : ℕ → ℕ} (hw : PowerClassCountsInvariantDegree X τ Q g h)
    {D : X →₀ ℤ} (hD : AbsoluteGrothendieck.ClassGroupPTorsion.Inv τ D) (hd : AbsoluteGrothendieck.ClassGroupPTorsion.dg D = 1) : PowerClassCounts X τ Q g h := by
  intro r hr
  refine ⟨(hw r hr).1, fun n hn => (hw r hr).2 n hn ⟨n • D, ?_, ?_⟩⟩
  · exact AbsoluteGrothendieck.ClassGroupPTorsion.invariant_perm_pow (fun x => by simp [hD x]) r
  · rw [AbsoluteGrothendieck.ClassGroupPTorsion.zetaNorm_degree_nsmul, hd, mul_one]

end FunctionFieldChebotarev
end G
end PadicSections
