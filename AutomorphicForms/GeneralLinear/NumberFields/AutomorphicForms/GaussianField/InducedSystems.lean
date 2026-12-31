import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.LocalFactors
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.RepresentedSums
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Preliminaries

open NumberField Filter Complex RamanujanSelberg MeasureTheory Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.NoTransfers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top
open GeneralLinearForms.ProductsFromTransfers (tn)
open GeneralLinearForms.Descent (IR auxiliary_assembly_step_holds degs allFieldsUnramifiedCharacterRules_holds was waP unr fl)
open GeneralLinearForms.LanglandsGroupStatements.Pair
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K]

variable {P : Finset (Pl ℚ)} {S : Finset (Pl K)} {α β : Sys K} {γ : Sys ℚ} {n : ℕ}
theorem ind_at (o : Over P S) (e : ∀ w ∉ S, α w = β w) : ∀ p ∉ P, inductionToRat α p = inductionToRat β p := fun p hp =>
  (s_InducedParameters_St_prj ℚ K p α).2.2.2.1 β fun w hw => e w fun c => hp (hw ▸ (o w).1 c)
theorem rk_chr {e : Pl K → ℂ} (h : Chr e) : IsCuspidalSystemOfRank ∅ 1 (ch e) := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨v, -⟩ := (degs K).inf.exists
  exact ⟨f, (hf v (by simp)).1.symm, hf⟩
theorem tw_eq (α : Sys K) (e : Pl K → ℂ) : tw α e = tn (ch e) α := funext fun v => by simp [tw, tn, ten, ch, mul_comm]
theorem one_tensorSystem (α : Sys K) : tn one α = α := funext fun _ => one_tensor _
theorem Has.congr {Y : RealIsobaricSum K} (h : Has Y α) (e : α =ᶠ[cofinite] β) : Has Y β := ⟨h.1, (h.2.and e).mono fun _ h => h.2 ▸ h.1⟩
theorem exists_cuspidal_of_norm_one (h : IsWeaklyAutomorphic α) (i : HasMeanInnerProduct (tr α) (tr α) 1) : ∃ S, IsUnimodularCuspidalOff S α := by
  obtain ⟨S, r, c, hc, e⟩ := h.fam
  rcases r with _ | r
  · exact (one_ne_zero (unique i (hasDirichletMean_zero_of_eventually_zero ((ev_notMem S).mono fun v hv => by simp [tr, e v hv])))).elim
  have z := (Descent.Part.two (hc 0).wa (IsWeaklyAutomorphic.sum Finset.univ (fun i : Fin r => c i.succ) fun i _ => (hc _).wa)
    ((ev_notMem S).mono fun v hv => by simp [e v hv, Fin.sum_univ_succ]) i).resolve_left (Descent.Part.ne (hc 0))
  obtain ⟨⟨f, hf⟩, h1⟩ := hc 0
  refine (exists_par_cus_of_eventually_sat (f := f) (((ev_notMem S).and z).mono fun v ⟨hv, z⟩ => ?_)).imp fun _ h => h.2
  rw [e v hv, Fin.sum_univ_succ, ← Finset.sum_apply, z, Pi.zero_apply, add_zero]
  exact ⟨hf v hv, h1 v hv⟩
theorem zero_lr (h : IsWeaklyAutomorphic α) (v) : 0 ∉ lr α v := by
  obtain ⟨_, _, -, -, p⟩ := (s_lr K (unr K)).ex α h v
  simpa using p 0

end GeneralLinearForms.NoTransfers
