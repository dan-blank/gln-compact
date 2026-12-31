import ArtinConjecture.SolubleLayers.Lagrangians.Statement
import ArtinConjecture.SolubleLayers.Lagrangians.CentredCoordinates
noncomputable section
namespace ArtinSoluble.T
open Filter Ultra Z Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {B : Base p} {ι Γ A A' : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [CommRing A] [CommRing A']

lemma norm_p_lt : ‖(p : Ultra ℂ_[p])‖ < 1 := by
  rw [← map_natCast (algebraMap ℂ_[p] _), norm_const, ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']; exact Padic.norm_p_lt_one
instance : PComplete p (UltrapowerIntegers p) :=
  ⟨Ball.isAdicComplete (Submodule.fg_span_singleton _) ((Ideal.span_singleton_le_iff_mem _).2 (Ball.mem_max.2 norm_p_lt))⟩

namespace Setting
variable (X : Setting B ι Γ)
instance (J : Finset ι) : IsFiniteZpModule p (X.Tor J) :=
  have := X.zpFinite; have : IsClosed (X.ker J : Set Γ) := Subgroup.isClosed_topologicalClosure _; IsFiniteZpModule.quotient _
lemma ker_le {H : Type} [CommGroup H] [TopologicalSpace H] [T1Space H] (π : Γ →ₜ* H) {J : Finset ι} (h : ∀ i ∉ J, π (X.τ i) = 1) :
    X.ker J ≤ π.toMonoidHom.ker :=
  Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 (Set.image_subset_iff.2 h)) (isClosed_singleton.preimage π.continuous)
variable {X} {Θ : X.Series A} {D D' : Finset ι → Iwasawa A (X.Tor ∅)}
lemma IsLead.map (h : X.IsLead Θ D) (f : A →+* A') : X.IsLead (fun J => mapCoeff _ f (Θ J)) fun J => mapCoeff _ f (D J) := fun J =>
  let ⟨a, e, h⟩ := h J; ⟨mapCoeff _ f a, by simp [e], by rw [push_mapCoeff, h]⟩
end Setting

end ArtinSoluble.T
