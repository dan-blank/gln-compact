import ArtinConjecture.AllFields.Assembly.NullHomotopy.CayleyHamilton
import ArtinConjecture.AllFields.Assembly.Chart
noncomputable section
set_option linter.unusedSectionVars false
open CategoryTheory
open scoped Classical
namespace ArtinAllFields.Top.StageAnnihilator
open HomotopyCayleyHamilton
variable {Λ Λ' B V P Q E Γ Δ Δ' α : Type} [CommRing Λ] [CommRing Λ'] [CommRing B] [Algebra Λ B] [AddCommGroup V] [Module Λ V] [Module B V]
  [IsScalarTower Λ B V] [AddCommGroup P] [Module Λ P] [AddCommGroup Q] [Module Λ' Q] [CommGroup E] [Group Γ] [CommGroup Δ] [CommGroup Δ']
  [Fintype α] {τ : E →* B}

theorem exists_equivariant {d : Δ →* E} (inj : Function.Injective d) : ∃ r : E → Δ, ∀ x e, r (d x * e) = x * r e := by
  have (e : E) : ∃ x, d x = (e : E ⧸ d.range).out⁻¹ * e := QuotientGroup.eq.1 (QuotientGroup.out_eq' (e : E ⧸ d.range))
  choose r hr using this
  refine ⟨r, fun x e => inj ?_⟩
  rw [map_mul, hr, hr, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff (N := d.range) (d x)).2 ⟨x, rfl⟩, one_mul, mul_left_comm]

variable [Fintype Δ] [Fintype Δ']

structure Graded (τ : E →* B) (gr : V →ₗ[Λ] E →₀ V) : Prop where
  sum : ∀ v, ∑ e ∈ (gr v).support, gr v e = v
  eqv : ∀ a v e, gr (τ a • v) (a * e) = τ a • gr v e

variable {gr : V →ₗ[Λ] E →₀ V}

theorem Graded.integral (h : Graded τ gr) (m : E → V →ₗ[Λ] P) : ∃ l : V →ₗ[Λ] P, (∀ v, l v = ∑ e ∈ (gr v).support, m e (gr v e)) ∧
    ∀ a v, l (τ a • v) = ∑ e ∈ (gr v).support, m (a * e) (τ a • gr v e) := by
  refine ⟨Finsupp.lsum Λ m ∘ₗ gr, fun _ => rfl, fun a v => ?_⟩
  change ∑ e ∈ (gr (τ a • v)).support, m e (gr (τ a • v) e) = _
  refine (Finset.sum_equiv (Equiv.mulLeft a) ?_ ?_).symm <;> simp [h.eqv, ((Group.isUnit a).map τ).smul_eq_zero]

theorem Graded.exists_norm (h : Graded τ gr) (d : Δ →* E) (r : E → Δ) (hr : ∀ x e, r (d x * e) = x * r e) :
    ∃ ψ : V →ₗ[Λ] V, (∀ s, ∑ x, τ (d x) • ψ (τ (d x⁻¹) • s) = s) ∧ ∀ a, (∀ e, r (a * e) = r e) → ∀ v, ψ (τ a • v) = τ a • ψ v := by
  obtain ⟨ψ, h1, h2⟩ := h.integral (P := V) fun e => if r e = 1 then .id else 0
  refine ⟨ψ, fun s => ?_, fun a ha v => ?_⟩
  · simp only [h2, Finset.smul_sum, hr, inv_mul_eq_one]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun e _ => ?_).trans (h.sum s)
    rw [Fintype.sum_eq_single (r e) fun x hx => by simp [hx]]
    simp [smul_smul, ← map_mul]
  · rw [h2, h1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [ha]; split_ifs <;> simp

local notation "𝕃" => AddMonoidAlgebra Λ (α → ℤ)

theorem Graded.projective [Module 𝕃 V] [IsScalarTower Λ 𝕃 V] [Module.Projective Λ V] (h : Graded τ gr) {l : Multiplicative (α → ℤ) →* E}
    {d : Δ →* E} (inj : Function.Injective (l.coprod d)) (hl : ∀ (n : α → ℤ) (v : V), mon Λ n • v = τ (l (.ofAdd n)) • v) :
    Module.Projective 𝕃 V ∧ Higman 𝕃 V (τ.comp d) := by
  obtain ⟨r, hr⟩ := exists_equivariant inj
  have r1 (n e) : r (l n * e) = (n, 1) * r e := by simpa using hr (n, 1) e
  have r2 (x e) : r (d x * e) = (1, x) * r e := by simpa using hr (1, x) e
  constructor
  · refine .of_lifting_property'' fun f hf => ?_
    obtain ⟨s, hs⟩ := exists_lift (LinearMap.id : V →ₗ[Λ] V) (f.restrictScalars Λ) hf
    obtain ⟨t, h1, h2⟩ := h.integral fun e => mon Λ (r e).1.toAdd • s ∘ₗ (mon Λ (-(r e).1.toAdd) • (LinearMap.id : V →ₗ[Λ] V))
    have : Lin (Finset.univ : Finset α) t := fun j _ v => by
      rw [hl, h2, h1, Finset.smul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp [r1, ← hl, smul_smul, ← mon_add]
    refine ⟨⟨t.toAddHom, this.map_smul⟩, LinearMap.ext fun v => ?_⟩
    change f (t v) = v
    have hs (v) : f (s v) = v := hs v
    simp [h1, hs, smul_smul, ← mon_add, h.sum]
  · obtain ⟨ψ, e, c⟩ := h.exists_norm d (fun e => (r e).2) (by simp [r2])
    have : Lin (Finset.univ : Finset α) ψ := fun j _ v => by rw [hl, hl, c _ (by simp [r1])]
    exact ⟨⟨ψ.toAddHom, this.map_smul⟩, e⟩

structure Univ {π : Λ →+* Λ'} (τ : E →* B) (ψ : E →* Λ') (a : V →ₛₗ[π] Q) : Prop where
  eqv : ∀ x v, a (τ x • v) = ψ x • a v
  span : ∀ S : Submodule Λ' Q, (∀ v, a v ∈ S) → ∀ q, q ∈ S
  lift : ∀ (M : Type) [AddCommGroup M] [Module Λ' M] (u : V →ₛₗ[π] M), (∀ x v, u (τ x • v) = ψ x • u v) →
    ∃ l : Q →ₗ[Λ'] M, ∀ v, l (a v) = u v

variable {π : Λ →+* Λ'} {ψ : E →* Λ'} {a : V →ₛₗ[π] Q}

variable (a) in
def onChains (X : Type) : (X →₀ V) →ₛₗ[π] X →₀ Q :=
  ⟨⟨Finsupp.mapRange a a.map_zero, fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩
@[simp] theorem onChains_apply {X : Type} (f : X →₀ V) (x) : onChains a X f x = a (f x) := rfl
@[simp] theorem onChains_single {X : Type} (x : X) (v : V) : onChains a X (.single x v) = .single x (a v) :=
  Finsupp.mapRange_single (hf := a.map_zero)

theorem Univ.chains (h : Univ τ ψ a) (X : Type) : Univ τ ψ (onChains a X) := by
  refine ⟨fun x v => by ext; simp [h.eqv], fun S hS q => ?_, fun M _ _ u hu => ?_⟩
  · induction q using Finsupp.induction_linear with
    | zero => simp
    | add _ _ p q => exact add_mem p q
    | single x q => exact h.span (S.comap (Finsupp.lsingle x)) (fun v => by simpa using hS (.single x v)) q
  · choose l hl using fun x : X => h.lift M (u.comp (Finsupp.lsingle (R := Λ) x)) fun e v => by simpa using hu e (.single x v)
    refine ⟨Finsupp.lsum Λ' l, fun v => ?_⟩
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add _ _ p q => simp only [map_add, p, q]
    | single x q => simp [hl]

end ArtinAllFields.Top.StageAnnihilator
