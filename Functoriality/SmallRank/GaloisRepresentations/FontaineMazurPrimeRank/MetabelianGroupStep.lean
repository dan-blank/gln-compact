import Mathlib
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CyclicMatrices
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CurveStepStatement
import Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.InverseTranspose
import Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.Defs
import Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.AdjointRationalConjugacy
import Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.RationalTransvections
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.IntermediateStatements
import Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
section

open scoped commutatorElement

namespace DworkFamily.F.Fr

theorem gs {Γ Q R E : Type} [Group Γ] [Group Q] [Group R] [Group E] (α : Γ →* Q) (β : Γ →* R) (ι : E →* Q)
    (Γ₁ : Subgroup Γ) (S0 : Set Γ) (c₀ : E) (h1 : ∀ g, ∃ e, α g = ι e) (h2 : ∀ e, ∃ g, α g = ι e)
    (nn : ∀ M : Subgroup E, M.Normal → (∀ B, ⁅c₀, B⁆ ∈ M) → M = ⊤)
    (hab : ∀ a b : Γ, ⁅a, b⁆ ∈ Γ₁) (hβ : ∀ a ∈ Γ₁, ∀ b ∈ Γ₁, β a * β b = β b * β a)
    (hconj : ∀ g ∈ S0, ∀ h, h * g * h⁻¹ ∈ S0) (g₀ : Γ) (hg₀ : g₀ ∉ Γ₁)
    (hc : ∀ g, g ∉ Γ₁ → α g = ι c₀ → g ∈ S0) (hk : ∀ g, α g = 1 → β g = 1 → g ∈ S0) :
    Subgroup.closure S0 = ⊤ := by
  have perf : commutator E = ⊤ := nn _ inferInstance fun B =>
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have step : ∀ S : Subgroup Γ, (∀ e, ∃ v ∈ S, α v = ι e) → ∀ e, ∃ v ∈ ⁅S, S⁆, α v = ι e := by
    intro S hS e
    let W : Subgroup E := ((⁅S, S⁆).map α).comap ι
    have hW : commutator E ≤ W := by
      refine Subgroup.commutator_le.2 fun a _ b _ => ?_
      obtain ⟨u, hu, eu⟩ := hS a
      obtain ⟨v, hv, ev⟩ := hS b
      refine ⟨⁅u, v⁆, Subgroup.commutator_mem_commutator hu hv, ?_⟩
      rw [map_commutatorElement, map_commutatorElement, eu, ev]
    have : e ∈ W := hW (perf ▸ Subgroup.mem_top e)
    obtain ⟨v, hv, ev⟩ := this
    exact ⟨v, hv, ev⟩
  let D1 : Subgroup Γ := ⁅(⊤ : Subgroup Γ), ⊤⁆
  let D2 : Subgroup Γ := ⁅D1, D1⁆
  have a0 : ∀ e, ∃ v ∈ (⊤ : Subgroup Γ), α v = ι e := fun e => by
    obtain ⟨g, hg⟩ := h2 e; exact ⟨g, Subgroup.mem_top _, hg⟩
  have a2 : ∀ e, ∃ v ∈ D2, α v = ι e := step _ (step _ a0)
  have d1 : D1 ≤ Γ₁ := Subgroup.commutator_le.2 fun a _ b _ => hab a b
  have d21 : D2 ≤ D1 := Subgroup.commutator_le_left _ _
  have d2 : ∀ v ∈ D2, β v = 1 := by
    have : D2 ≤ β.ker := Subgroup.commutator_le.2 fun a ha b hb => by
      rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact hβ a (d1 ha) b (d1 hb)
    exact fun v hv => this hv
  let H : Subgroup Γ := Subgroup.closure S0
  have Hn : H.Normal := ⟨fun x hx h => by
    have : H ≤ H.comap (MulAut.conj h).toMonoidHom := (Subgroup.closure_le _).2 fun g hg =>
      Subgroup.subset_closure (by simpa using hconj g hg h)
    simpa using this hx⟩
  let M : Subgroup E := ((H ⊓ β.ker).map α).comap ι
  have Mn : M.Normal := ⟨fun x ⟨h, hh, e⟩ y => by
    obtain ⟨g, hg⟩ := h2 y
    refine ⟨g * h * g⁻¹, ⟨Hn.conj_mem _ hh.1 g, ?_⟩, ?_⟩
    · have : β h = 1 := hh.2
      simp [this]
    · simp [hg, e]⟩
  have lift : ∀ g, g ∉ Γ₁ → ∃ v ∈ D2, v * g ∈ S0 := by
    intro g hg
    obtain ⟨e, he⟩ := h1 g
    obtain ⟨v, hv, ev⟩ := a2 (c₀ * e⁻¹)
    refine ⟨v, hv, hc _ (fun h => hg ?_) ?_⟩
    · exact (Subgroup.mul_mem_cancel_left _ (d1 (d21 hv))).1 h
    · rw [map_mul, ev, he, map_mul, map_inv, inv_mul_cancel_right]
  have Mtop : M = ⊤ := by
    refine nn M Mn fun B => ?_
    obtain ⟨e₀, he₀⟩ := h1 g₀
    obtain ⟨v, hv, ev⟩ := a2 (c₀ * e₀⁻¹)
    have s : v * g₀ ∈ S0 := hc _ (fun h => hg₀ ((Subgroup.mul_mem_cancel_left _ (d1 (d21 hv))).1 h))
      (by rw [map_mul, ev, he₀, map_mul, map_inv, inv_mul_cancel_right])
    have eα : α (v * g₀) = ι c₀ := by rw [map_mul, ev, he₀, map_mul, map_inv, inv_mul_cancel_right]
    obtain ⟨w, hw, ew⟩ := a2 B
    refine ⟨⁅v * g₀, w⁆, ⟨?_, ?_⟩, ?_⟩
    · rw [commutatorElement_def]
      have h0 : v * g₀ ∈ H := Subgroup.subset_closure s
      have e : v * g₀ * w * (v * g₀)⁻¹ * w⁻¹ = (v * g₀) * (w * (v * g₀)⁻¹ * w⁻¹) := by group
      rw [e]
      exact H.mul_mem h0 (Hn.conj_mem _ (H.inv_mem h0) w)
    · show β ⁅v * g₀, w⁆ = 1
      rw [map_commutatorElement, d2 w hw, commutatorElement_one_right]
    · rw [map_commutatorElement, map_commutatorElement, eα, ew]
  have inM : ∀ e, ∃ h ∈ H, β h = 1 ∧ α h = ι e := fun e => by
    have : e ∈ M := Mtop ▸ Subgroup.mem_top e
    obtain ⟨h, hh, e'⟩ := this
    exact ⟨h, hh.1, hh.2, e'⟩
  have out : ∀ g, g ∉ Γ₁ → g ∈ H := by
    intro g hg
    obtain ⟨v, hv, s⟩ := lift g hg
    obtain ⟨e, he⟩ := h1 v
    obtain ⟨w, hw, bw, ew⟩ := inM e⁻¹
    have hx : w * (v * g) ∈ H := H.mul_mem hw (Subgroup.subset_closure s)
    have hk' : (w * (v * g))⁻¹ * g ∈ H := by
      refine Subgroup.subset_closure (hk _ ?_ ?_)
      · simp [ew, he]
      · simp [bw, d2 v hv]
    have : g = (w * (v * g)) * ((w * (v * g))⁻¹ * g) := by group
    rw [this]
    exact H.mul_mem hx hk'
  refine eq_top_iff.2 fun g _ => ?_
  by_cases hg : g ∈ Γ₁
  · have h3 : g * g₀ ∉ Γ₁ := fun h => hg₀ ((Subgroup.mul_mem_cancel_left _ hg).1 h)
    have : g = (g * g₀) * g₀⁻¹ := by group
    rw [this]
    exact H.mul_mem (out _ h3) (H.inv_mem (out _ hg₀))
  · exact out g hg
end DworkFamily.F.Fr
end
section

open scoped Matrix Classical commutatorElement
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DworkFamily.F.Fr
open DworkFamily.R

section ad
variable {n : ℕ} {K : Type} [Field K]

lemma inner_one_apply (M : Mat n K) : C.inn (1 : Mat n K) M = M := by simp [C.inn]

def adg : GL (Fin n) K →* Equiv.Perm (Mat n K) where
  toFun X := ⟨C.inn X.val, C.inn X⁻¹.val, fun M => by
      show (C.inn X⁻¹.val ∘ C.inn X.val) M = M
      rw [H.inn_comp_inn, inv_mul_cancel, Units.val_one]; exact inner_one_apply M, fun M => by
      show (C.inn X.val ∘ C.inn X⁻¹.val) M = M
      rw [H.inn_comp_inn, mul_inv_cancel, Units.val_one]; exact inner_one_apply M⟩
  map_one' := by
    apply Equiv.ext; intro M
    show C.inn (1 : GL (Fin n) K).val M = M
    rw [Units.val_one]; exact inner_one_apply M
  map_mul' A B := by
    apply Equiv.ext; intro M
    show C.inn (A * B).val M = (C.inn A.val ∘ C.inn B.val) M
    rw [H.inn_comp_inn]

end ad

section main
variable {n p f : ℕ} {K : Type} [Field K] [IsAlgClosed K] [Fact p.Prime] [CharP K p]

def S0 {G' : Type} (q : ℕ) (Γ : Set G') (ρ τ : G' → GL (Fin n) K) : Set G' :=
  {g | g ∈ Γ ∧ ∃ Z : GL (Fin n) K, C.Fix q Z.val ∧ adg (τ g) * adg Z = adg Z * adg (ρ g)}

end main
end DworkFamily.F.Fr
end
end
