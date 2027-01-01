import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.Steps
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RiemannHypothesis.CompletionZeros
import GaussianModel.AllRanks.Main

open NumberField Filter Complex RamanujanSelberg MeasureTheory Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.NoTransfers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top
open GeneralLinearForms.ProductsFromTransfers (tn)
open GeneralLinearForms.Descent (IR auxiliary_assembly_step_holds degs allFieldsUnramifiedCharacterRules_holds was waP unr fl)
open GeneralLinearForms.Link.G (pol pol_diff pol_ne differentiable_prod_eulerFactor prod_eulerFactor_ne_zero eul_add idt less conv up)
variable {k : Type} [Field k] [NumberField k] {S T : Finset (Pl k)} {α β γ : Sys k} {n N : ℕ} {Λ Λ' : ℂ → ℂ}

theorem IsCuspidalSystemOfRank.card (h : IsCuspidalSystemOfRank S n α) : ∀ v ∉ S, (α v).card = n ∧ ∀ z ∈ α v, ‖z‖ = 1 := fun v hv =>
  let ⟨f, e, p⟩ := h; ⟨(p v hv).1.trans e, unr k f v _ (p v hv)⟩
theorem IsCuspidalSystemOfRank.cuspCondition₂ (h : IsCuspidalSystemOfRank S n α) : IsUnimodularCuspidalOff S α := ⟨h.imp fun _ h => h.2, fun v hv => (h.card v hv).2⟩
theorem IsCuspidalSystemOfRank.pos (h : IsCuspidalSystemOfRank S n α) : 0 < n := let ⟨f, e, _⟩ := h; e ▸ f.pos
theorem IsCuspidalSystemOfRank.mono (h : IsCuspidalSystemOfRank S n α) (s : S ⊆ T) : IsCuspidalSystemOfRank T n α := h.imp fun _ h => ⟨h.1, fun v hv => h.2 v fun c => hv (s c)⟩
theorem IsCuspidalSystemOfRank.congr (h : IsCuspidalSystemOfRank S n α) (e : ∀ v ∉ S, α v = β v) : IsCuspidalSystemOfRank S n β := h.imp fun _ h => ⟨h.1, fun v hv => e v hv ▸ h.2 v hv⟩
theorem rk_of (h : IsUnimodularCuspidalOff S α) : ∃ n, IsCuspidalSystemOfRank S n α := let ⟨⟨f, p⟩, _⟩ := h; ⟨_, f, rfl, p⟩
theorem norm_eq_one_of_mem_ten {a b : Multiset ℂ} (h : ∀ z ∈ a, ‖z‖ = 1) (h' : ∀ z ∈ b, ‖z‖ = 1) : ∀ z ∈ ten a b, ‖z‖ = 1 := fun z hz => by
  obtain ⟨x, hx, hz⟩ := Multiset.mem_bind.1 hz
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
  rw [norm_mul, h x hx, h' y hy, one_mul]
theorem tensor_comm₃ (a b : Multiset ℂ) : ten a b = ten b a := by
  rw [ten, Multiset.bind_map_comm]; simp only [ten, mul_comm]
theorem finsetSum_tensorMultiset {ι : Type} (s : Finset ι) (a : ι → Multiset ℂ) (b : Multiset ℂ) : ten (∑ i ∈ s, a i) b = ∑ i ∈ s, ten (a i) b := by
  induction s using Finset.induction_on with
  | empty => simp [ten]
  | insert i s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, ← ih]; exact Multiset.add_bind ..
section
variable {r : ℕ} {c : Fin r → Sys k} {d : Fin r → ℕ}
theorem Fam.card (h : Fam S γ c d) : ∀ v ∉ S, (γ v).card = ∑ i, d i ∧ ∀ z ∈ γ v, ‖z‖ = 1 := fun v hv => by
  rw [h.2 v hv, Multiset.card_sum]
  refine ⟨Finset.sum_congr rfl fun i _ => ((h.1 i).card v hv).1, fun z hz => ?_⟩
  obtain ⟨i, -, hz⟩ := Multiset.mem_sum.1 hz
  exact ((h.1 i).card v hv).2 z hz
theorem Fam.mono (h : Fam S γ c d) (s : S ⊆ T) : Fam T γ c d := ⟨fun i => (h.1 i).mono s, fun v hv => h.2 v fun x => hv (s x)⟩
end
theorem fam_of (h : IsWeaklyAutomorphic γ) : ∃ (S : _) (r : ℕ) (c : Fin r → Sys k) (d : _), Fam S γ c d := by
  obtain ⟨S, r, c, hc, e⟩ := h.fam
  choose d hd using fun i => rk_of (hc i)
  exact ⟨S, r, c, d, hd, e⟩
theorem weaklyAutomorphic_conj (h : IsWeaklyAutomorphic γ) : IsWeaklyAutomorphic (cj γ) := by
  obtain ⟨S, r, c, hc, e⟩ := h.fam
  refine (IsWeaklyAutomorphic.sum Finset.univ (fun i => cj (c i)) fun i _ => IsUnimodularCuspidalOff.wa (S := S) ?_).congr ((ev_notMem S).mono fun v hv => ?_)
  · obtain ⟨⟨f, hf⟩, h1⟩ := hc i
    obtain ⟨g, hg⟩ := twists_and_conjugates_conjugation k f
    refine ⟨⟨g, fun v hv => hg v _ (hf v hv)⟩, fun v hv z hz => ?_⟩
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    rw [RCLike.norm_conj, h1 v hv y hy]
  · simp only [Finset.sum_apply, SatakeSystemBackground.cj, e _ hv]
    exact (map_sum (Multiset.mapAddMonoidHom _) _ _).symm
end GeneralLinearForms.NoTransfers
