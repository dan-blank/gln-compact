import GaussianModel.FormsAsCovers.NearClass.Lift.Main

noncomputable section
namespace FormsAsCovers.Near.Lift
open RamanujanBound Grand GaussianFoundations.Laurent QuaternionForms Finset
variable {G B 𝕊 A : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike 𝕊 B] [AddSubgroupClass 𝕊 B] {𝒜 : G → 𝕊} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} [Ring A] {𝔽 : Frame A 𝔸} {K W τ : Type} [OpField K] [AddCommGroup W] [Module A W] [SetLike τ W] [AddSubgroupClass τ W]
  {σ : A →+* K} {S : Set Site}

theorem Acyclic.quot {f : B →+* A} {U V : ℕ → τ} (u : Acyclic 𝔸 f fun k => (U k : Set W)) (v : Acyclic 𝔸 f fun k => (V k : Set W)) (le : ∀ k, ∀ w ∈ U k, w ∈ V k)
    {c} (m : ∀ T, c T ∈ V #T) (z : ∀ T, kos 𝔸 f c T ∈ U #T) : ∃ b, ∀ T, b T ∈ V #T ∧ c T - kos 𝔸 f b T ∈ U #T := by
  obtain ⟨a, n, e⟩ := u _ z (kos_kos c)
  obtain ⟨b, k, e⟩ := v (c - a) (fun T => sub_mem (m T) (le _ _ (n T))) (by rw [map_sub, e, sub_self])
  exact ⟨b, fun T => ⟨k T, by simpa [e] using n T⟩⟩

namespace Source
variable (N : Source 𝔽 σ S) {a b : 𝔽.nef}

abbrev filtered : Filtered 𝔽 Kᵐᵒᵖ := ⟨ℕ → K, (Module.toModuleEnd Kᵐᵒᵖ (ℕ → K)).comp σ, N.sec, N.act_mem⟩

theorem good (g : 𝔽.nef) : 𝔸.Good N.filtered.mod g := Filtered.good (E := N.filtered) N.exact g

variable (h : ∃ e ∈ 𝒜 (a - b), 𝔽.val e = 1)
include h

theorem sec_le (g) : N.sec (g + b) ≤ N.sec (g + a) := h.elim fun e k _ m => by simpa [k.2] using N.act_mem (g' := g + a) (a := e) (by simpa using k.1) m

end Source

end FormsAsCovers.Near.Lift
