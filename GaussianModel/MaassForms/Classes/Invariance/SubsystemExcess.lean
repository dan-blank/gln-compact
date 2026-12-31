import GaussianModel.MaassForms.Variety.Hull.Map
import GaussianModel.MaassForms.Variety.Hull.Family
import GaussianModel.MaassForms.Variety.StableHull.Main
import GaussianModel.MaassForms.RichFields.SiteRelations

noncomputable section
namespace Maass.Invariance
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Hulls

section
variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {k k' F : SubField Ω} {E E' X R : Sys Ω} {N A : Ω.Sub Unit} {δ δ' c c' θ θ' Λ : ℝ}

def StableOn (k : SubField Ω) (S : Set Site) (N A : Ω.Sub Unit) (δ : ℝ) : Prop := ∀ Y Y' K, On Sᶜ Y → On Sᶜ Y' → k Y → k Y' → k K → K ≤ N ⊓ Y →
  exc K Y' / rk N ≤ exc K (A ⊔ Y') / exc N A + δ * exc Y Y'

def Stable (k : SubField Ω) (E : Sys Ω) (δ : ℝ) : Prop := ∀ S : Set Site, S.Countable →
  ∃ (N A : _) (T : Set Site), T.Countable ∧ Disjoint S T ∧ On T N ∧ On T A ∧ sys N A = E ∧ StableOn k T N A δ

theorem Stable.one : Stable k 1 0 := fun _ _ => ⟨⊤, ⊥, ∅, by simp [StableOn, Sys.one_def]⟩

theorem Stable.mono (h : Stable k' E δ) (l : k ≤ k') (d : δ ≤ δ') : Stable k E δ' := fun S c => by
  obtain ⟨N, A, T, t, i, n, a, e, h⟩ := h S c
  exact ⟨N, A, T, t, i, n, a, e, fun Y Y' K a b y y' m le => (h Y Y' K a b (l y) (l y') (l m) le).trans (by have := exc_nonneg Y Y'; gcongr)⟩

theorem Stable.mul (h : Stable k E δ) (h' : Stable k' E' δ') (l : k ≤ k') (e : E.Over k k') (e' : E'.Over k F) : Stable k (E * E') (δ + δ') := by
  intro S c
  obtain ⟨N, A, T, t, d, n, a, rfl, p⟩ := h S c
  obtain ⟨M, B, U, u, d', m, b, rfl, q⟩ := h' _ (c.union t)
  rw [Sys.over_sys] at e e'
  refine ⟨N ⊓ M, A ⊔ B, _, t.union u, by sites, by sites, by sites, (sys_mul n a (by sites) (by sites)).symm, fun Y Y' K o o' y y' x le => ?_⟩
  have p := p (M ⊓ Y) Y' K (by sites) (by sites) (k.inf e'.1 y) y' x (by rwa [← inf_assoc])
  have q := q (N ⊓ Y) (A ⊔ Y') K (by sites) (by sites) (l (k.inf e.1 y)) (k'.sup e.2.1 (l y')) (l x) (by rwa [inf_left_comm, ← inf_assoc])
  rw [inf_comm, excess_inf_eq_mul_rk₂ o o' (by sites)] at p
  rw [excess_inf_sup_of_on_compl₂ n a (by sites) (by sites), sup_left_comm, ← sup_assoc] at q
  rw [excess_inf_sup_of_on_compl₂ n a (by sites) (by sites), Indep.rk_inf (by sites)]
  have r := e.2.2; have r' := e'.2.2; have s := r.trans_le (excess_le_rk₂ ..); have s' := r'.trans_le (excess_le_rk₂ ..)
  field_simp at p q ⊢
  nlinarith [mul_le_mul_of_nonneg_left p r'.le, mul_le_mul_of_nonneg_left q s.le]

end

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {X R T : ∀ n, Sys (Ω n)} {a : ι → ℝ} {κ c θ : I → ℝ} {C Λ : ℝ}

end Maass.Invariance
