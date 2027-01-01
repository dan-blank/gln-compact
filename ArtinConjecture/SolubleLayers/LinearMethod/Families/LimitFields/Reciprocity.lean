import ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.HeckeCharacters
import ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.LimitForms
import ArtinConjecture.SolubleLayers.ZetaCocycles.Transfer
import ArtinConjecture.SolubleLayers.ZetaCocycles.AlgebraicCharacterExistence
import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Characters
noncomputable section
namespace ArtinSoluble.L.Fam.Hecke
open Filter Topology
open Z (IsFieldSeq IsSetSeq)
variable {p : ℕ} [hp : Fact p.Prime] (B : Base p) {L : LimitField p} {G : ℕ → Subgroup GQ}

theorem toAbsoluteGalois_dec (g : 𝔾 p) (s) : toAbsoluteGalois p (B.dec g s) = B.toZ.loc (toAbsoluteGalois p g) s := by
  rw [← one_mul (toAbsoluteGalois p g), B.toZ.loc_mul_left]; simp [B.dec_apply, B.dec₀_eq]

theorem setSeq_p : IsSetSeq (pPlaces p) fun _ => {v | v.char = p} := fun v =>
  (Eq.congr_left (Place.char_ofSeq v)).trans Germ.coe_eq

variable {B} in
theorem _root_.ArtinSoluble.L.Fam.IsLift.exists_fixed {χ : Ch L} {χ' k} (h : IsLift B χ χ' k) : ∃ (G : _) (α : _) (n : ℕ), 0 < n ∧ ArtinSoluble.C.IsAlg B.toZ G α k ∧
    ∀ x : L.toSubgroup, toAbsoluteGalois p x ∈ G → α (toAbsoluteGalois p x) ^ n = (χ x : ℂ_[p]) ^ n := by
  obtain ⟨G, hG, -⟩ := Cheb.exists_seq L
  obtain ⟨n, n0, e⟩ := h.pow
  obtain ⟨m, a⟩ := ((h.alg G hG).and (e G hG)).exists
  exact ⟨_, _, n, n0, a⟩

variable {B} in
theorem _root_.ArtinSoluble.L.Fam.IsLift.wt_comp {χ : Ch L} {χ' k} (h : IsLift B χ χ' k) (g : 𝔾 p) (s : PadicAbsoluteGaloisGroup₂ p) :
    wt (B.comp g χ) (s.toAlgHom.comp (B.fld L g).val) = k (toAbsoluteGalois p (B.dec₀ s * g)) := by
  obtain ⟨G, α, n, n0, a, e⟩ := h.exists_fixed
  refine (wt_of_isAlg B.toZ a (toAbsoluteGalois p g) (χ.comp (B.loc L g)) n0 (fun s => ?_) s).trans ?_
  · rw [← toAbsoluteGalois_dec]; exact e (B.loc L g s)
  · simp [← toAbsoluteGalois_dec, B.dec_apply, mul_assoc]

variable [B.Over L.toSubgroup]

end ArtinSoluble.L.Fam.Hecke
