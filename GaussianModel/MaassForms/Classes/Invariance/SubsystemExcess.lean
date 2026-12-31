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

theorem Stable.le_hull (h : Stable k E δ) (e : E.Over k F) : (1 - δ) * (E.size / E.rank) ≤ E.hull k (E.size / E.rank) := by
  obtain ⟨N, A, T, -, -, -, -, rfl, p⟩ := h ∅ (by simp)
  obtain ⟨n, -, r⟩ := Sys.over_sys.1 e
  have s := r.trans_le (excess_le_rk₂ ..)
  rw [Sys.hull_sys, Sys.size_sys, Sys.rank_sys, ← mul_div_assoc]; gcongr
  refine le_unnormalisedHull_of_le n (by positivity) fun K x l => ?_
  have := p ⊤ ⊥ K (by simp) (by simp) (by simp) (by simp) x (by simpa)
  simp at this; rw [excess_of_ge₂ l]; field_simp at this ⊢; linarith

def Lacks (k : SubField Ω) (X R : Sys Ω) (c θ : ℝ) : Prop := ∃ N A, sys N A = R ∧
  ∃ C J, sys C A = X ∧ k C ∧ k J ∧ C ⊔ J ≤ N ∧ exc N (C ⊔ J) ≤ c * exc N A ∧ exc J A ≤ θ * exc N A

theorem Lacks.out (h : Lacks k X (sys N A) c θ) :
    ∃ C J, sys C A = X ∧ k C ∧ k J ∧ C ⊔ J ≤ N ∧ exc N (C ⊔ J) ≤ c * exc N A ∧ exc J A ≤ θ * exc N A := by
  obtain ⟨N, A, e, C, J, rfl, c, j, l, p, q⟩ := h
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 e
  refine ⟨perm g C, perm g J, by simp, k.perm_mem g c, k.perm_mem g j, ?_, ?_, by simpa⟩ <;> rw [← GaussianFoundations.Hom.map_sup]
  exacts [(perm g).mono l, by simpa [-GaussianFoundations.Hom.map_sup]]

theorem Lacks.map {k' : SubField Ω'} (h : Lacks k X R c θ) (σ : PartialFieldEmb F Ω') (le : k ≤ F) (into : ∀ K : Ω.Sub Unit, k K → k' (σ K)) (r : R.Over k F) :
    Lacks k' (X.map σ.toPPoint) (R.map σ.toPPoint) c θ := by
  obtain ⟨N, A, rfl, C, J, rfl, c, j, l, p, q⟩ := h
  obtain ⟨n, a, -⟩ := Sys.over_sys.1 r
  have s := le (k.sup c j)
  refine ⟨σ N, σ A, (Sys.map_sys σ.toPPoint (le n) a).symm, σ C, σ J, (Sys.map_sys σ.toPPoint (le c) a).symm, into _ c, into _ j, ?_⟩
  rw [← σ.map_sup (le c) (le j), σ.exc_apply_apply (le n) s, σ.exc_apply_apply (le n) a, σ.exc_apply_apply (le j) a]
  exact ⟨σ.mono s (le n) l, p, q⟩

def HasSmallMeanMultiplicity (k : SubField Ω) (R : Sys Ω) (c θ : ℝ) : Prop := ∃ X : Sys Ω, X.source = ⊥ ∧ Lacks k X R c θ

theorem source_sys_eq_bot : (sys N A).source = ⊥ ↔ N = ⊥ := by
  rw [← rk_eq_zero, ← rk_eq_zero (a := N), ← Sys.size_sys N A]; rfl

theorem few_sys_iff_exists_excess_le : HasSmallMeanMultiplicity k (sys N A) c θ ↔ ∃ J, k J ∧ J ≤ N ∧ exc N J ≤ c * exc N A ∧ exc J A ≤ θ * exc N A := by
  refine ⟨fun ⟨X, z, h⟩ => ?_, fun ⟨J, h⟩ => ⟨_, source_sys_eq_bot.2 rfl, N, A, rfl, ⊥, J, rfl, by simpa using h⟩⟩
  obtain ⟨C, J, rfl, p⟩ := h.out
  exact ⟨J, by simpa [source_sys_eq_bot.1 z] using p⟩

theorem HasSmallMeanMultiplicity.one : HasSmallMeanMultiplicity k 1 1 0 := few_sys_iff_exists_excess_le.2 ⟨⊥, by simp⟩

theorem HasSmallMeanMultiplicity.map {k' : SubField Ω'} (h : HasSmallMeanMultiplicity k R c θ) (σ : PartialFieldEmb F Ω') (le : k ≤ F) (into : ∀ K : Ω.Sub Unit, k K → k' (σ K)) (r : R.Over k F) :
    HasSmallMeanMultiplicity k' (R.map σ.toPPoint) c θ := let ⟨_, z, h⟩ := h; ⟨_, source_sys_eq_bot.2 (by simp [z]), h.map σ le into r⟩

theorem HasSmallMeanMultiplicity.mul (h : HasSmallMeanMultiplicity k X c θ) (h' : HasSmallMeanMultiplicity k R c' θ') (x : X.Over k F) (r : R.Over k F) : HasSmallMeanMultiplicity k (X * R) (c * c') (θ + θ') := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨J, j, l, p, q⟩ := few_sys_iff_exists_excess_le.1 h
  obtain ⟨M, B, S, t, o, m, b, rfl⟩ := R.exists_apart ![N, A, J]
  have n : On S N := o 0; have a : On S A := o 1; have i : On S J := o 2
  obtain ⟨K, ⟨j', l', p', q'⟩, i'⟩ : ∃ K, (k K ∧ K ≤ M ∧ exc M K ≤ c' * exc M B ∧ exc K B ≤ θ' * exc M B) ∧ On Sᶜ K := by
    obtain ⟨K, j, l, p, q⟩ := few_sys_iff_exists_excess_le.1 h'
    obtain ⟨g, e, i⟩ := exists_perm_off_family t (X := ![M, B]) (Fin.forall_fin_two.2 ⟨m, b⟩) fun _ : Unit => K
    refine ⟨_, ?_, i ()⟩
    rw [← show perm g M = M from e 0, ← show perm g B = B from e 1]
    exact ⟨k.perm_mem g j, (perm g).mono l, by simpa, by simpa⟩
  rw [Sys.over_sys] at x r
  rw [sys_mul n a m b, few_sys_iff_exists_excess_le, excess_inf_sup_of_on_compl₂ n a m b]
  refine ⟨N ⊓ M ⊓ (J ⊔ K), k.inf (k.inf x.1 r.1) (k.sup j j'), inf_le_left, ?_, ?_⟩
  · rw [excess_self_inf₃, excess_inf_sup_of_on_compl₂ n i m i']; linarith [mul_le_mul p p' (exc_nonneg ..) ((exc_nonneg ..).trans p)]
  · grw [kernel_inf_sup n i m i', inf_of_le_right l, inf_of_le_right l', excess_sup_le₂, excess_inf_sup_of_on_compl₂ i a m b, excess_inf_sup_of_on_compl₂ n a i' b]
    nlinarith [x.2.2, r.2.2]

theorem HasSmallMeanMultiplicity.hull_le (h : HasSmallMeanMultiplicity k R c θ) (r : R.Over k F) (l : 0 ≤ Λ) : R.hull k Λ ≤ c + Λ * θ := by
  obtain ⟨N, A, rfl⟩ := R.exists_rep
  obtain ⟨J, j, -, p, q⟩ := few_sys_iff_exists_excess_le.1 h
  rw [Sys.hull_sys, div_le_iff₀ (Sys.over_sys.1 r).2.2]; grw [rawHull_le l j]; nlinarith

end

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {X R T : ∀ n, Sys (Ω n)} {a : ι → ℝ} {κ c θ : I → ℝ} {C Λ : ℝ}

end Maass.Invariance
