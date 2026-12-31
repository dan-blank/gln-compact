import ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Unipotent.Filtrations
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation
open CategoryTheory ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.EF.Sh

variable {R Γ I A : Type} [CommRing R] [Group Γ] [AddCommGroup A] [Module R A]

theorem conj_isMap {Φ : Sys R Γ I A} (v : Φ.Valid) (Δ : Subgroup Γ) (hΔ : Δ.Normal) (z : Γ) :
    (restrictToSubgroup Φ Δ).IsMap (restrictToSubgroup Φ Δ) (fun γ => ⟨z * γ * z⁻¹, hΔ.conj_mem _ γ.2 z⟩) (Φ.act z) (Φ.ρ z) where
  act γ i := by
    show Φ.act z (Φ.act (γ : Γ) i) = Φ.act (z * γ * z⁻¹) (Φ.act z i)
    rw [← v.act_mul, ← v.act_mul]
    congr 1
    group
  lin s _ := ⟨fun a _ b _ => (v.lin z).map_add a b, fun r a _ => (v.lin z).map_smul r a⟩
  eqv γ s _ a _ := by
    show Φ.ρ z (Φ.ρ (γ : Γ) a) = Φ.ρ (z * γ * z⁻¹) (Φ.ρ z a)
    rw [← v.ρ_mul, ← v.ρ_mul]
    congr 1
    group
  sub s _ a m := v.sub_act z s a m
  null s _ a _ n := v.null_act z s a n

end ArtinAllFieldsProofs.StrataBlockAnnihilation
