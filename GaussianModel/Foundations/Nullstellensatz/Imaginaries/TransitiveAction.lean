import GaussianModel.Foundations.Nullstellensatz.Flat.Types

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Imaginaries
open Galois MeasureTheory Filter Topology Set Lin.Sub

variable {V : ℕ → Type} {K L F Ω Ω' : Lin} [Tensor K] [Tensor L] [Tensor F] [Tensor Ω] [Tensor Ω']

variable [Complete K] [Complete L] [Complete Ω] [Complete Ω'] {T ι κ : Type} [Finite ι] [Finite κ] [MeasurableSpace T]

def Common (σ : SitedFieldEmbedding F Ω) (σ' : SitedFieldEmbedding F Ω') (u : Label Ω T) (u' : Label Ω' T) (A : T → Ω.Sub ι) (A' : T → Ω'.Sub ι) : Prop :=
  ∃ S : Set Site, S.Countable ∧ (∀ t, On S (A t) ∧ On S (A' t)) ∧ ∀ (g : Equiv.Perm Site) U, u.In (On U) → u'.In (On U) → Disjoint S (g '' U) →
    ∃ X, (u.image (perm g)).HasIntegral A (σ X) ∧ (u'.image (perm g)).HasIntegral A' (σ' X)

namespace Common
variable {σ : SitedFieldEmbedding F Ω} {σ' : SitedFieldEmbedding F Ω'} {u : Label Ω T} {u' : Label Ω' T} {A B : T → Ω.Sub ι} {A' B' : T → Ω'.Sub ι}

theorem const (X : F.Sub ι) {Y Y'} (e : σ X = Y) (e' : σ' X = Y') : Common σ σ' u u' (fun _ => Y) fun _ => Y' := by
  subst e e'; obtain ⟨S, c, o⟩ := exists_on X
  exact ⟨S, c, by simp [o], fun g _ a b d => ⟨X, Label.hasIntegral_on (a.copy g) (σ.on (On.compl o d.symm)), Label.hasIntegral_on (b.copy g) (σ'.on (On.compl o d.symm))⟩⟩

protected theorem map (f : Mat ι κ) : Common σ σ' u u' A A' → Common σ σ' u u' (fun t => (A t).map f) fun t => (A' t).map f :=
  fun ⟨S, c, o, h⟩ => ⟨S, c, fun t => ⟨Class.map _ (o t).1, Class.map _ (o t).2⟩, fun g U a b d =>
    let ⟨X, x, y⟩ := h g U a b d; ⟨X.map f, by simpa using x.map f, by simpa using y.map f⟩⟩

protected theorem comap (f : Mat κ ι) : Common σ σ' u u' A A' → Common σ σ' u u' (fun t => (A t).comap f) fun t => (A' t).comap f :=
  fun ⟨S, c, o, h⟩ => ⟨S, c, fun t => ⟨Class.comap _ (o t).1, Class.comap _ (o t).2⟩, fun g U a b d =>
    let ⟨X, x, y⟩ := h g U a b d; ⟨X.comap f, by simpa using x.comap f, by simpa using y.comap f⟩⟩

protected theorem inf : Common σ σ' u u' A A' → Common σ σ' u u' B B' → Common σ σ' u u' (fun t => A t ⊓ B t) fun t => A' t ⊓ B' t :=
  fun ⟨S, c, o, h⟩ ⟨S', c', o', h'⟩ => ⟨S ∪ S', c.union c', fun t => ⟨Class.inf _ (On.inl (o t).1) (On.inr (o' t).1),
    Class.inf _ (On.inl (o t).2) (On.inr (o' t).2)⟩, fun g U a b d =>
    let ⟨X, x, y⟩ := h g U a b (d.mono_left (by simp)); let ⟨Y, x', y'⟩ := h' g U a b (d.mono_left (by simp))
    ⟨X ⊓ Y, by simpa using x.inf x', by simpa using y.inf y'⟩⟩

theorem copy (k : Equiv.Perm Site) : Common σ σ' u u' A A' → Common σ σ' u u' (fun t => perm k (A t)) fun t => perm k (A' t) :=
  fun ⟨S, c, o, h⟩ => ⟨_, c.image k, fun t => ⟨On.image (o t).1 k, On.image (o t).2 k⟩, fun g U a b d =>
    let ⟨X, x, y⟩ := h (k⁻¹ * g) U a b ((disjoint_image_iff k.injective).1 (by simpa [image_image] using d))
    ⟨perm k X, by simpa using x.copy k, by simpa using y.copy k⟩⟩

end Common

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] (ρ : Galois.Action Γ L)

variable [IsTopologicalGroup Γ] [CompactSpace Γ]

end GaussianFoundations.Nullstellensatz.Imaginaries
