import Mathlib
import AnabelianGeometry.Foundations.ProfiniteGroups.FilteredConjugacy.CocycleStatements

namespace PadicSections
namespace G

structure PshData {A P : Type} [Group A] [TopologicalSpace A] [Group P] (F : PshFilt A)
    (N : Subgroup P) (ph : P) (R : Set (P →* A)) (rho' : P →* A) where
  normal : N.Normal
  gen : ∀ x : P, ∃ g ∈ N, ∃ s : ℤ, x = g * ph ^ s
  stab : ∀ r ∈ R, ∀ ka ∈ F.K 1, (MulAut.conj ka).toMonoidHom.comp r ∈ R
  M : ℕ → Type
  instM : ∀ j, AddCommGroup (M j)
  nu : ∀ j, F.K j →* Multiplicative (M j)
  nu_surj : ∀ j, 1 ≤ j → Function.Surjective (nu j)
  nu_ker : ∀ j, 1 ≤ j → ∀ a : F.K j, nu j a = 1 ↔ (a : A) ∈ F.K (j + 1)
  norm : ∀ r ∈ R, ∀ j x (a : A), a ∈ F.K j → r x * a * (r x)⁻¹ ∈ F.K j
  act : (P →* A) → ∀ j, P → M j →+ M j
  act_nu : ∀ (r : P →* A) (hr : r ∈ R) j x (a : F.K j),
    nu j ⟨r x * a * (r x)⁻¹, norm r hr j x a a.2⟩ =
      Multiplicative.ofAdd (act r j x (Multiplicative.toAdd (nu j a)))
  act_one : ∀ r ∈ R, ∀ j, act r j 1 = AddMonoidHom.id (M j)
  act_mul : ∀ r ∈ R, ∀ j x y m, act r j (x * y) m = act r j x (act r j y m)
  inv0 : ∀ r ∈ R, ∀ j, 1 ≤ j → ∀ m, (∀ g ∈ N, act r j g m = m) → m = 0
  adm : (P →* A) → ∀ j, (P → M j) → Prop
  adm_sub : ∀ r ∈ R, ∀ j c m, adm r j c → adm r j (fun x => c x - (act r j x m - m))
  adm_d : ∀ r ∈ R, ∀ j, 1 ≤ j → ∀ hd : (∀ x, rho' x * (r x)⁻¹ ∈ F.K j),
    adm r j (fun x => Multiplicative.toAdd (nu j ⟨rho' x * (r x)⁻¹, hd x⟩))
  res : ∀ r ∈ R, ∀ j, 1 ≤ j → ∀ c, adm r j c → IsAdditiveActionCocycle (act r j) c →
    ∃ m, ∀ g ∈ N, c g = act r j g m - m

attribute [instance] PshData.instM

end G
end PadicSections
