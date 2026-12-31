import GaussianModel.Foundations.Nullstellensatz.Imaginaries.SeparablyClosed
import GaussianModel.Foundations.Nullstellensatz.Imaginaries.TransitiveAction
import GaussianModel.Foundations.Nullstellensatz.Flat.Main

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Imaginaries
open Galois Filter Topology Set Lin.Sub

variable {V : ℕ → Type} {K L Ω : Lin} [Tensor K] [Complete K] [Tensor L] [Complete L] [Tensor Ω] [Complete Ω] {τ τ' : TypeOverField K V}
  {D : TypeOverField K (SumIndex V V) → ℝ}

omit [Complete L] [Complete Ω] in
theorem exists_flat_amalgam (rich : Rich K) {j : SitedFieldEmbedding K L} {i : SitedFieldEmbedding K Ω} (h : FlatExt j) (h' : FlatExt i) :
    ∃ (E : Extension K) (σ : SitedFieldEmbedding L E.Ω) (σ' : SitedFieldEmbedding Ω E.Ω), FlatExt E.j ∧ σ.comp j = E.j ∧ σ'.comp i = E.j := by
  obtain ⟨N, _, τ, s, flat, q⟩ : ∃ (N : Lin) (_ : Sited N) (τ : SitedFieldEmbedding L N) (s : SitedFieldEmbedding Ω N), FlatExt s ∧ τ.comp j = s.comp i := by
    obtain ⟨R, c, r⟩ := exists_infinite_sites
    obtain ⟨_, 𝒰, _, K', _, _, Λ, _, ⟨e⟩⟩ := h.exists_imitation c r
    obtain ⟨τ, q, -⟩ := e.exists_fEmb
    obtain ⟨Ω', _, _, Λ', _⟩ := exists_fUltra 𝒰 fun _ => Ω
    exact ⟨_, _, (MatrixExtension.map (Λ.fEmb Λ' fun _ => i)).comp τ, _, (FlatExt.diagonal Λ').flatExt_scalar_comp, SitedFieldEmbedding.ext fun _ _ X => by
      simp [show τ (j X) = _ from fEmb_congr q X, SitedUltraproduct.diagonal_apply, SitedUltraproduct.fEmb_lim]⟩
  have k := isCommutative_membersOf (fun _ : Unit => τ) (by simp)
  obtain ⟨M, _, σ, m⟩ := exists_fEmb_class k.tight fun g _ x _ _ A a i => by
    rw [← (perm g⁻¹).rk_eq, perm_tens]; simpa using x (k.perm_mem (g := g⁻¹) a (by simp)) (by simpa using i.perm g⁻¹)
  obtain ⟨a, rfl⟩ := exists_fEmb_lift σ τ fun _ _ X => m.1 (tight_of_member k ⟨(), X, rfl⟩)
  obtain ⟨b, rfl⟩ := exists_fEmb_lift σ s fun _ _ X => m.1 fun _ _ _ _ i => by rw [← tens_comm, rk_reindex, flat.free X i.symm, mul_comm]
  obtain ⟨E, φ, g, f, e⟩ := (h'.trans (flat.of_comp σ)).exists_point
  obtain ⟨α, x⟩ := exists_fEmb_of_good g a fun X _ _ Y ⟨S, x, y⟩ => by
    rw [← σ.rk_eq]; simpa [tens] using m.2 ⟨Y, rfl⟩ ⟨(), X, rfl⟩ ⟨S, σ.on x, σ.on y⟩
  obtain ⟨β, y⟩ := exists_fEmb_of_good g b (flat.of_comp σ).free
  exact ⟨E, α, β, f rich, SitedFieldEmbedding.ext fun _ _ X => by simp [x, e, show a (j X) = b (i X) from σ.eq_iff.1 (fEmb_congr q X)], by ext1; simp [y, e]⟩

def FlatType (τ : TypeOverField K V) : Prop := ∃ (E : Extension K) (B : _), FlatExt E.j ∧ typeOver E.j B = τ

theorem FlatType.pair (rich : Rich K) (h : FlatType τ) (h' : FlatType τ') :
    ∃ (E : Extension K) (B B' : _), FlatExt E.j ∧ typeOver E.j B = τ ∧ typeOver E.j B' = τ' := by
  obtain ⟨_, B, h, rfl⟩ := h; obtain ⟨_, B', h', rfl⟩ := h'
  obtain ⟨E, σ, σ', f, a, b⟩ := exists_flat_amalgam rich h h'
  exact ⟨E, B.image σ, B'.image σ', f, by simp [← a], by simp [← b]⟩

variable (C : Closure K)

def Above (τ : TypeOverField K V) (θ : TypeOverField C.Ω V) : Prop := ∃ (E : Extension C.Ω) (B : _), typeOver (E.j.comp C.j) B = τ ∧ typeOver E.j B = θ

omit [Complete Ω] in
variable {C} in
theorem Above.down {θ} (a : Above C τ θ) {j : SitedFieldEmbedding C.Ω Ω} {B} (e : typeOver j B = θ) : typeOver (j.comp C.j) B = τ := by
  obtain ⟨E, A, t, rfl⟩ := a; simpa [t] using congrArg (TermValueList.restrict C.j fun _ => id) e

omit [Complete Ω] in
@[simp] theorem twist_comp (j : SitedFieldEmbedding C.Ω Ω) (g) : (j.comp (C.ρ g)).comp C.j = j.comp C.j :=
  SitedFieldEmbedding.ext fun _ _ X => congrArg (j ·) (C.ρ.fixed_apply.1 (C.fixed.ge (C.j.range_self X)) g)

variable (rich : Rich K)
include rich

theorem topHasPackingsAndExchange_of_range_le {F : SubField C.Ω} (l : C.j.range ≤ F) : F.Rich := C.largest.1.top.rich_of_intermediate (rich.image C.j) l le_top

theorem separablyClosed : SeparablyClosed C.Ω := fun E g ι _ X => by
  obtain ⟨L, _, _, i, l, h⟩ := theorem_B rich
  obtain ⟨σ, s, -⟩ := theorem_B_unique C.largest l
  obtain ⟨Y, e⟩ := h _ (E.j.comp σ) (by convert g using 1; ext κ _ Y; simpa using (Function.Surjective.exists (p := (E.j · = Y)) (@s κ _)).symm) X
  exact ⟨_, e⟩

variable {C} (fl : FlatType τ)
include fl

variable [Spectral] (sep : UltraproductSeparablyClosed) (h : IsCompactInvariant τ D)
include sep h

end GaussianFoundations.Nullstellensatz.Imaginaries
