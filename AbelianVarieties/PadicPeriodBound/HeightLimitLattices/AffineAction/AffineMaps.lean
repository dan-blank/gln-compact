import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.PeriodBound.JetsAtTorsionPoints
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.Basic

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone MumfordTateTateForms Setup Arena
universe u v
namespace Ca

variable {R Kd : Type} [Fintype R] [DecidableEq R] [Fintype Kd] {S : Setup R Kd} {A : Arith}

variable {Ar : Arena A S} {V : S.reg.tower.Sight} {Lk : Ar.Lk V}

theorem pol_of_le {ι : ℕ → Type} (x : ∀ j, ι j → ℤ) (c : ℕ) (h : ∀ j a, |x j a| ≤ c * S.N j) : S.Pol x := by
  obtain ⟨e, he⟩ := S.N_le
  refine ⟨c + e, .of_forall fun j a => ?_⟩
  have p := S.P₀_ge j
  have h1 : S.N j ≤ S.P₀ j ^ e := Nat.le_of_dvd (by positivity) (he j).2
  have h2 : c ≤ S.P₀ j ^ c := (Nat.lt_pow_self (by omega)).le
  have h3 : c * S.N j ≤ S.P₀ j ^ (c + e) := by rw [pow_add]; exact Nat.mul_le_mul h2 h1
  rw [Int.norm_eq_abs]
  exact_mod_cast (h j a).trans (by exact_mod_cast h3)

theorem tr_mem (b : ∀ j, Matrix R (S.C j) ℤ) (c : ℕ) (h : ∀ j r x, |b j r x| ≤ c * S.N j) :
    (fun j => Aff.tr (b j)) ∈ S.BoundedTranslationShearSubgroup :=
  Subgroup.subset_closure (.inl ⟨b, pol_of_le _ c fun j a => h j a.1 a.2, rfl⟩)

end Ca
end HeightLimitLattices
