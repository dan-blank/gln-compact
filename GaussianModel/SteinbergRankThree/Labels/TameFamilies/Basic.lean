import GaussianModel.SteinbergRankThree.Labels.TameFamilies.Bipolar
import GaussianModel.SteinbergRankThree.Labels.Approximate.Defs
import GaussianModel.SteinbergRankThree.Labels.Jets.CauchyBounds

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations Maass RankTwoForms Half Filter Matrix MeasureTheory
open scoped Kronecker

variable [Datum] {σ : Scale} {U : σ → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)] {α P : Type} [Leaf P] {K : Lin} [Tensor K] [ValuedField K]
  [AdicField σ K] {R : Chart fun i => Jet P (σ.N i)} {S T : Set Site} {c c' : P → Bop K}

namespace IsTame

theorem const {x : Bop K} (d : Disjoint S R.sites) (o : x.On S) (n : ‖x‖ ≤ 1) : IsTame R S fun _ => x :=
  ⟨by sites, fun _ _ _ _ _ _ _ _ _ k => k.mul_left n (by sites)⟩

theorem zero : IsTame R S fun _ => (0 : Bop K) := ⟨by simp, by simp [Spanned]⟩

theorem one : IsTame R S fun _ => (1 : Bop K) := ⟨by simp, by simp⟩

theorem add (h : IsTame R S c) (k : IsTame R S c') : IsTame R S fun z => c z + c' z :=
  ⟨fun z => (h.1 z).add (k.1 z), fun R' d _ z ρ _ _ d' l s => by simp only [add_mul]; exact (h.2 R' d z ρ d' l s).add (k.2 R' d z ρ d' l s)⟩

theorem neg (h : IsTame R S c) : IsTame R S fun z => -c z :=
  ⟨fun z => (h.1 z).neg, fun R' d _ z ρ _ _ d' l s => by simp only [neg_mul]; exact (h.2 R' d z ρ d' l s).neg⟩

theorem sub (h : IsTame R S c) (k : IsTame R S c') : IsTame R S fun z => c z - c' z := by simpa only [sub_eq_add_neg] using h.add k.neg

theorem mul (h : IsTame R S c) (k : IsTame R S c') : IsTame R S fun z => c z * c' z :=
  ⟨fun z => (h.1 z).mul (k.1 z), fun R' d _ z ρ _ _ d' l s => by simpa only [mul_assoc] using h.2 R' d z ρ d' l (k.2 R' d z ρ d' l s)⟩

theorem sum {γ : Type*} {F : Finset γ} {c : γ → P → Bop K} (h : ∀ b ∈ F, IsTame R S (c b)) : IsTame R S fun z => ∑ b ∈ F, c b z :=
  Finset.sum_fn F c ▸ Finset.sum_induction c (IsTame R S) (fun _ _ => add) zero h

theorem mono (h : IsTame R S c) (l : S ⊆ T) : IsTame R T c :=
  ⟨fun z => (h.1 z).mono (by gcongr), fun R' d _ z ρ _ _ d' => h.2 R' d z ρ (d'.mono_left l)⟩

theorem perm (h : IsTame R S c) (g : Equiv.Perm Site) : IsTame (R.move g) (g '' S) fun z => g • c z := by
  refine ⟨fun z => by simpa [Set.image_union] using (h.1 z).perm g, fun R' d α z ρ Λ s d' l k => ?_⟩
  have inv {ι : σ → Type} (R : Chart ι) (g : Equiv.Perm Site) : (R.move g).move g⁻¹ = R := by
    cases R; simp [Chart.move, Finset.image_image, Equiv.Perm.inv_def]
  obtain ⟨R', rfl⟩ : ∃ Q : Chart _, Q.move g = R' := ⟨R'.move g⁻¹, by simpa using inv R' g⁻¹⟩
  have d₀ : Disjoint R.sites R'.sites := (Finset.disjoint_image g.injective).1 d
  have e : (R.move g).tens (R'.move g) d = (R.tens R' d₀).move g := by
    simp only [Chart.move, Chart.tens, Finset.image_union, Chart.mk.injEq, heq_eq_eq, true_and]
    funext i u c s; simp [Finset.piecewise, ← Equiv.eq_symm_apply]
  rw [e] at k ⊢
  replace k := k.perm g⁻¹
  rw [inv] at k
  simpa only [smul_mul', smul_inv_smul] using (h.2 R' d₀ z ρ (by simpa [Set.disjoint_image_iff g.injective] using d') l k).perm g

theorem pull (h : IsTame R S c) {φ ψ : P → P} (a : IsFn ⊥ φ) (b : IsFn ⊥ ψ) (e : ∀ z, ψ (φ z) = z) :
    IsTame R S fun z => (ordOp K R fun i => jetPull (σ.N i) φ z) * c (φ z) * ordOp K R fun i => jetPull (σ.N i) ψ (φ z) := by
  refine ⟨fun z => by have := h.1 (φ z); sites, fun R' d α z ρ Λ s d' l k => ?_⟩
  have map {Λ Λ' s} {y : α → _} (k : Spanned (K := K) (R.tens R' d) Λ s) (o : ∀ j, Ordinary (y j))
      (l : ∀ i, ∀ v ∈ Λ i, (fun j => y j i ⊗ₖ 1 *ᵥ v j) ∈ (Λ' i : Set _)) : Spanned (R.tens R' d) Λ' fun j => ordOp K R (y j) * s j := fun A q oq t => by
    rw [Finset.sum_congr rfl fun j m => by rw [← mul_assoc, ordOp_tens_mul_fst d (oq j m) (o j)]]
    exact k A _ (fun j m => (oq j m).mul ((o j).kronecker .one)) (t.mono fun i t v m => by simpa using t _ (l i v m))
  obtain ⟨ρ', m⟩ := exists_mapsTo_region a ρ
  simp only [mul_assoc]
  refine map (Λ := fun i => {v | (fun j => jetPull (σ.N i) φ (z j) ⊗ₖ 1 *ᵥ v j) ∈ Λ i}) (h.2 R' d _ ρ' d' (l.mono fun i l f int v k => ?_)
    (map k (fun _ => ordinary_jetPull b _) ?_)) (fun _ => ordinary_jetPull a _) fun _ _ => id
  · simpa [← mul_kronecker_mul, jetPull_mul_jetMul a int.1] using l (fun y => f (φ y)) ⟨int.1.comp a, fun y k => int.2 _ (m y k)⟩ _ k
  · simp [← mul_kronecker_mul, jetPull_inverse a b e]

end IsTame

namespace Labelling
variable {Γ : Type} [Group Γ] [MulAction Γ P] {H : Type} [MulAction Γ H] [MeasureSpace H] {Z₀ : Set H} (L : Labelling P K Γ Z₀)

@[simps] def copy (g : Equiv.Perm Site) : Labelling P K Γ Z₀ where
  sites := g '' L.sites
  countable := L.countable.image g
  chart := L.chart.move g
  chart_one := by simpa using congr(g • $L.chart_one)
  disjoint := by simpa [Set.disjoint_image_iff g.injective] using L.disjoint
  cut Z := g • L.cut Z
  isCut := ⟨by simp [L.isCut.univ], fun a b => by simp [L.isCut.inter a b], fun a b d => by simp [L.isCut.union a b d], by simpa using @L.isCut.rank_eq⟩
  on_cut Z := (L.on_cut Z).perm g
  norm_cut := by simpa using L.norm_cut
  move γ z := g • L.move γ z
  move_one := by simp [L.move_one]
  move_cut γ z _ m := by simpa using congr(g • $(L.move_cut γ z m))
  move_mul γ δ z := by simpa using congr(g • $(L.move_mul γ δ z))
  tame γ := by simpa using (L.tame γ).perm g

end Labelling
end SteinbergRankThree
