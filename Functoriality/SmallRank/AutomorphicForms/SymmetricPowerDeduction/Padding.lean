import Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.ParameterAlgebra
import Functoriality.SmallRank.LFunctions.DirichletSeriesPositivity.Places
import Functoriality.SmallRank.Lattices.HeckeHeights.Statement
import Functoriality.SmallRank.AutomorphicForms.ConstantTerms.TranslationAnnihilators
import Functoriality.SmallRank.LFunctions.DirichletSeriesPositivity.Gamma
section
open Filter Topology
namespace SymmetricPowerDeduction
open Loc AutomorphicData
variable {W : AutomorphicData} {F K : TotallyRealSubfield}

theorem toRealWeilRep_inl (c : Bool × ℝ) (x : ℝ) (m) : toRealWeilRep ((.inl c, x) ::ₘ m)
    = ((c.1, (x : ℂ) + c.2 * Complex.I) ::ₘ (toRealWeilRep m).1, (toRealWeilRep m).2) := by
  simp [toRealWeilRep, Multiset.filterMap_cons]
theorem toRealWeilRep_inr (c : ℕ+ × ℝ) (x : ℝ) (m) : toRealWeilRep ((.inr c, x) ::ₘ m)
    = ((toRealWeilRep m).1, (c.1, (x : ℂ) + c.2 * Complex.I) ::ₘ (toRealWeilRep m).2) := by
  simp [toRealWeilRep, Multiset.filterMap_cons]
theorem toRealWeilRep_rec (m) : m = (toRealWeilRep m).1.map (fun c => (.inl (c.1, c.2.im), c.2.re))
    + (toRealWeilRep m).2.map (fun c => (.inr (c.1, c.2.im), c.2.re)) := by
  induction m using Multiset.induction_on with
  | empty => simp [toRealWeilRep]
  | cons a m ih =>
    obtain ⟨c | c, x⟩ := a
    · rw [toRealWeilRep_inl]; simp [← ih]
    · rw [toRealWeilRep_inr]; simp [← ih]
theorem toRealWeilRep_inj {m m'} (h : toRealWeilRep m = toRealWeilRep m') : m = m' := by
  rw [toRealWeilRep_rec m, toRealWeilRep_rec m', h]
theorem smallExp {m : Multiset (RI × ℝ)} (h : ∀ a ∈ m, |a.2| < 1 / 2) : DirichletSeriesPositivity.SmallExp (toRealWeilRep m) := by
  constructor
  · intro c hc
    refine h (.inl (c.1, c.2.im), c.2.re) ?_
    rw [toRealWeilRep_rec m]; exact Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ hc))
  · intro c hc
    refine h (.inr (c.1, c.2.im), c.2.re) ?_
    rw [toRealWeilRep_rec m]; exact Multiset.mem_add.2 (.inr (Multiset.mem_map_of_mem _ hc))

end SymmetricPowerDeduction
end
section
open Filter Topology
namespace SymmetricPowerDeduction
open Loc AutomorphicData
variable {W : AutomorphicData} {F K : TotallyRealSubfield}

theorem holdsCodiscretely_one_sub_ne_zero {p : ℂ → ℂ} (hp : Differentiable ℂ p) (h : HoldsCodiscretely fun s => p s ≠ 0) :
    HoldsCodiscretely fun s => p (1 - s) ≠ 0 := by
  obtain ⟨s, hs⟩ := h.ex
  exact holdsCodiscretely_ne_zero_of_differentiable (hp.comp ((differentiable_const 1).sub differentiable_id)) ⟨1 - s, by simpa using hs⟩

theorem lam_ne {φ : W.Fam K} {P f : ℂ → ℂ} (hP : Differentiable ℂ P) (h0 : P ≠ 0)
    (a : IsLam φ P f) : ∃ s, f s ≠ 0 := by
  obtain ⟨S, x, hx⟩ := a.exists
  have h1 : ∀ᶠ s in 𝓝[≠] ((x + 1 : ℝ) : ℂ), x < s.re :=
    nhdsWithin_le_nhds ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp))
  obtain ⟨s, h2, h3⟩ := (h1.and (holdsCodiscretely_ne_zero_of_differentiable hP (ne_ex h0) _)).exists
  obtain ⟨z, a, b⟩ := hx s h2
  exact ⟨s, fun e => mul_ne_zero h3 a.ne (by rw [← b, e, zero_mul])⟩

end SymmetricPowerDeduction
end
