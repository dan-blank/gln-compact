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
theorem IsCuspidalSystemOfRank.flat (h : IsCuspidalSystemOfRank S n α) : Flat S n α := fun v hv => ⟨(h.card v hv).1.le, (h.card v hv).2⟩
theorem IsCuspidalSystemOfRank.mono (h : IsCuspidalSystemOfRank S n α) (s : S ⊆ T) : IsCuspidalSystemOfRank T n α := h.imp fun _ h => ⟨h.1, fun v hv => h.2 v fun c => hv (s c)⟩
theorem IsCuspidalSystemOfRank.congr (h : IsCuspidalSystemOfRank S n α) (e : ∀ v ∉ S, α v = β v) : IsCuspidalSystemOfRank S n β := h.imp fun _ h => ⟨h.1, fun v hv => e v hv ▸ h.2 v hv⟩
theorem rk_of (h : IsUnimodularCuspidalOff S α) : ∃ n, IsCuspidalSystemOfRank S n α := let ⟨⟨f, p⟩, _⟩ := h; ⟨_, f, rfl, p⟩
theorem IsCuspidalSystemOfRank.lr (h : IsCuspidalSystemOfRank S n α) : ∀ v ∉ S, lr α v = α v := fun v hv => by
  obtain ⟨f, -, p⟩ := h
  have s : ∀ v ∉ S, RealIsobaricSum.HasIsobaricSatakeParameters ⟨1, fun _ => f, 0⟩ v (α v) := fun v hv => (LocalInverseRoots.sat_iff fun _ => rfl).2 ⟨fun _ => α v, fun _ => p v hv, by simp⟩
  exact ((s_lr k (unr k)).sat _ α ⟨fun _ => rfl, (ev_notMem S).mono s⟩).2 v _ (s v hv)
theorem card_tensorMultiset (a b : Multiset ℂ) : (ten a b).card = a.card * b.card := by simp [ten, Multiset.card_bind]
theorem norm_eq_one_of_mem_ten {a b : Multiset ℂ} (h : ∀ z ∈ a, ‖z‖ = 1) (h' : ∀ z ∈ b, ‖z‖ = 1) : ∀ z ∈ ten a b, ‖z‖ = 1 := fun z hz => by
  obtain ⟨x, hx, hz⟩ := Multiset.mem_bind.1 hz
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
  rw [norm_mul, h x hx, h' y hy, one_mul]
theorem Flat.tn (h : Flat S n α) (h' : Flat S N β) : Flat S (n * N) (tn α β) := fun v hv =>
  ⟨(card_tensorMultiset _ _).trans_le (Nat.mul_le_mul (h v hv).1 (h' v hv).1), norm_eq_one_of_mem_ten (h v hv).2 (h' v hv).2⟩
theorem tensor_comm₃ (a b : Multiset ℂ) : ten a b = ten b a := by
  rw [ten, Multiset.bind_map_comm]; simp only [ten, mul_comm]
theorem tensor_assoc₃ (a b c : Multiset ℂ) : ten (ten a b) c = ten a (ten b c) := by
  simp [ten, Multiset.bind_assoc, Multiset.bind_map, Multiset.map_bind, mul_assoc]
theorem finsetSum_tensorMultiset {ι : Type} (s : Finset ι) (a : ι → Multiset ℂ) (b : Multiset ℂ) : ten (∑ i ∈ s, a i) b = ∑ i ∈ s, ten (a i) b := by
  induction s using Finset.induction_on with
  | empty => simp [ten]
  | insert i s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, ← ih]; exact Multiset.add_bind ..
theorem one_tensor (a : Multiset ℂ) : ten {1} a = a := by simp [ten]

section
variable {r : ℕ} {c : Fin r → Sys k} {d : Fin r → ℕ}
theorem Fam.card (h : Fam S γ c d) : ∀ v ∉ S, (γ v).card = ∑ i, d i ∧ ∀ z ∈ γ v, ‖z‖ = 1 := fun v hv => by
  rw [h.2 v hv, Multiset.card_sum]
  refine ⟨Finset.sum_congr rfl fun i _ => ((h.1 i).card v hv).1, fun z hz => ?_⟩
  obtain ⟨i, -, hz⟩ := Multiset.mem_sum.1 hz
  exact ((h.1 i).card v hv).2 z hz
theorem Fam.mono (h : Fam S γ c d) (s : S ⊆ T) : Fam T γ c d := ⟨fun i => (h.1 i).mono s, fun v hv => h.2 v fun x => hv (s x)⟩
theorem Fam.congr (h : Fam S γ c d) (e : ∀ v ∉ S, γ v = β v) : Fam S β c d := ⟨h.1, fun v hv => e v hv ▸ h.2 v hv⟩
end
theorem fam_of (h : IsWeaklyAutomorphic γ) : ∃ (S : _) (r : ℕ) (c : Fin r → Sys k) (d : _), Fam S γ c d := by
  obtain ⟨S, r, c, hc, e⟩ := h.fam
  choose d hd using fun i => rk_of (hc i)
  exact ⟨S, r, c, d, hd, e⟩
theorem Big.flat {lo : ℕ} (h : Big S lo N γ) : Flat S N γ := fun v hv => let ⟨_, _, _, f, _, l⟩ := h; ⟨(f.card v hv).1.trans_le l, (f.card v hv).2⟩
theorem Big.mono {lo : ℕ} (h : Big S lo N γ) (s : S ⊆ T) : Big T lo N γ := let ⟨r, c, d, f, l⟩ := h; ⟨r, c, d, f.mono s, l⟩
theorem IsCuspidalSystemOfRank.big {lo : ℕ} (h : IsCuspidalSystemOfRank S n α) (l : lo < n) : Big S lo n α := ⟨1, fun _ => α, fun _ => n, ⟨fun _ => h, by simp⟩, fun _ => l, by simp⟩

theorem weaklyAutomorphic_conj (h : IsWeaklyAutomorphic γ) : IsWeaklyAutomorphic (cj γ) := by
  obtain ⟨S, r, c, hc, e⟩ := h.fam
  refine (IsWeaklyAutomorphic.sum Finset.univ (fun i => cj (c i)) fun i _ => IsUnimodularCuspidalOff.wa (S := S) ?_).congr ((ev_notMem S).mono fun v hv => ?_)
  · obtain ⟨⟨f, hf⟩, h1⟩ := hc i
    obtain ⟨g, hg⟩ := twists_and_conjugates_conjugation k f
    refine ⟨⟨g, fun v hv => hg v _ (hf v hv)⟩, fun v hv z hz => ?_⟩
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    rw [RCLike.norm_conj, h1 v hv y hy]
  · simp only [Finset.sum_apply, cj, e _ hv]
    exact (map_sum (Multiset.mapAddMonoidHom _) _ _).symm
theorem tensorSystem_comm (α β : Sys k) : tn α β = tn β α := funext fun _ => tensor_comm₃ _ _
theorem euler_congr (e : ∀ v ∉ S, α v = β v) : HasSamePartialLFunction S α S β := fun Λ => by
  have : ∀ s, (fun v : {v // v ∉ S} => (eulerFactorPolynomial (α v) (qs v.1 s))⁻¹) = fun v : {v // v ∉ S} => (eulerFactorPolynomial (β v) (qs v.1 s))⁻¹ := fun s => funext fun v => by rw [e v v.2]
  simp only [IsEuler, this]
theorem euler_prod {ι : Type} (t : Finset ι) {c : ι → Sys k} {L : ι → ℂ → ℂ} (h : ∀ i, IsEuler S (fun v => eulerFactorPolynomial (c i v)) (L i)) (e : ∀ v ∉ S, γ v = ∑ i ∈ t, c i v) :
    IsEuler S (fun v => eulerFactorPolynomial (γ v)) fun s => ∏ i ∈ t, L i s := by
  refine (euler_congr (β := fun v => ∑ i ∈ t, c i v) e _).2 ?_
  clear e
  induction t using Finset.induction_on with
  | empty => intro s _; simp [eulerFactorPolynomial]
  | insert i t hi ih =>
    intro s hs
    simpa only [Finset.sum_insert hi, Finset.prod_insert hi, eul_add, mul_inv] using (h i s hs).mul (ih s hs)
theorem IsEntirePartialLFunction₃.prod {ι : Type} (t : Finset ι) {c : ι → Sys k} {L : ι → ℂ → ℂ} (h : ∀ i, IsEntirePartialLFunction₃ S (c i) (L i)) (e : ∀ v ∉ S, γ v = ∑ i ∈ t, c i v) :
    IsEntirePartialLFunction₃ S γ fun s => ∏ i ∈ t, L i s := ⟨.fun_finsetProd fun i _ => (h i).1, euler_prod t (fun i => (h i).2) e⟩
theorem IsEntirePartialLFunction₃.uniq (h : IsEntirePartialLFunction₃ S γ Λ) (h' : IsEntirePartialLFunction₃ S γ Λ') : Λ = Λ' :=
  AnalyticOnNhd.eq_of_eventuallyEq (z₀ := 3) (analyticOnNhd_univ_iff_differentiable.2 h.1) (analyticOnNhd_univ_iff_differentiable.2 h'.1)
    (mem_of_superset ((isOpen_lt continuous_const continuous_re).mem_nhds (show (2 : ℝ) < (3 : ℂ).re by norm_num)) fun s hs => (h.2 s hs).unique (h'.2 s hs))
theorem s_euler : St_euler := fun K _ _ P S N α o f Λ => forall₂_congr fun s hs => ⟨up o, fun h => by
  have p := (conv (fun v hv => ⟨(f v hv).1, fun z hz => ((f v hv).2 z hz).le⟩) (show 1 < s.re by linarith)).hasProd
  rwa [(up o p).unique h] at p⟩

end GeneralLinearForms.NoTransfers
