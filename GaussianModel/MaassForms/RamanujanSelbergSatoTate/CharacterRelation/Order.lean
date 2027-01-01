import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace Maass.Further.Relation
open Filter Topology Complex

variable {ι : Type*} {T : Finset ι} {f g : ℂ → ℂ} {s : ℂ} {m n : ℤ}

structure HasOrder (f : ℂ → ℂ) (s : ℂ) (n : ℤ) : Prop where
  meromorphic : MeromorphicAt f s
  eq : meromorphicOrderAt f s = n

namespace HasOrder

theorem zero (h : AnalyticAt ℂ f s) (z : f s ≠ 0) : HasOrder f s 0 :=
  ⟨h.meromorphicAt, by rw [h.meromorphicOrderAt_eq, h.analyticOrderAt_eq_zero.2 z]; rfl⟩

theorem one (h : AnalyticAt ℂ f s) (z : f s = 0) (d : deriv f s ≠ 0) : HasOrder f s 1 :=
  ⟨h.meromorphicAt, by rw [h.meromorphicOrderAt_eq, h.analyticOrderAt_eq_one_of_zero_deriv_ne_zero z d]; rfl⟩

theorem mul (h : HasOrder f s m) (k : HasOrder g s n) : HasOrder (fun z => f z * g z) s (m + n) :=
  ⟨h.1.mul k.1, (meromorphicOrderAt_mul h.1 k.1).trans (by rw [h.eq, k.eq]; rfl)⟩

theorem inv (h : HasOrder f s m) : HasOrder (fun z => (f z)⁻¹) s (-m) :=
  ⟨h.1.inv, (meromorphicOrderAt_inv (f := f)).trans (by rw [h.eq]; rfl)⟩

theorem prod {F : ι → ℂ → ℂ} {n : ι → ℤ} (h : ∀ i ∈ T, HasOrder (F i) s (n i)) :
    HasOrder (fun z => ∏ i ∈ T, F i z) s (∑ i ∈ T, n i) := by
  refine ⟨.fun_prod fun i m => (h i m).1, ?_⟩
  rw [meromorphicOrderAt_fun_prod fun i m => (h i m).1, WithTop.coe_sum]
  exact Finset.sum_congr rfl fun i m => (h i m).eq

end HasOrder

theorem order_eq_top (h : Meromorphic f) {x : ℂ} (e : meromorphicOrderAt f x = ⊤) (s : ℂ) : meromorphicOrderAt f s = ⊤ :=
  MeromorphicOn.meromorphicOrderAt_eq_top_of_isPreconnected (U := .univ) (fun z _ => h z) isPreconnected_univ trivial trivial e

end Maass.Further.Relation
