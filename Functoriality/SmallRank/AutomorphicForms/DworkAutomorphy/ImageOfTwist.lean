import Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.GrothendieckQuasiUnipotence
import Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.ChoiceOfPrime
import Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.Teichmuller
import Functoriality.SmallRank.AutomorphicForms.BrauerDescent.Statement
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace DworkFamily.CharacterTwistImage
open PolarisedDeformation

section tw
variable {l n : ℕ} [Fact l.Prime]

def residueUnit₃ (l : ℕ) [Fact l.Prime] : (Ol l)ˣ →* (kl l)ˣ := Units.map (IsLocalRing.residue (Ol l)).toMonoidHom

lemma diagonalRep_const_eq_smul_one {A : Type} [CommRing A] (ζ : G → Aˣ) (g : G) :
    (TensorProductLifting.dg (fun _ : Fin n => ζ) g).val = ((ζ g : Aˣ) : A) • (1 : Matrix (Fin n) (Fin n) A) := by
  rw [TensorProductLifting.diagonalCharacters_val₂, Matrix.smul_one_eq_diagonal]

lemma tw_val {A : Type} [CommRing A] (r : Rep n A) (θ : G → Aˣ) (g : G) :
    (TensorProductLifting.tw r θ g).val = ((θ g : Aˣ) : A) • (r g).val := by
  show (TensorProductLifting.dg (fun _ : Fin n => θ) g * r g).val = _
  rw [Units.val_mul, diagonalRep_const_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]

lemma dg_const_mem_center {A : Type} [CommRing A] (ζ : G → Aˣ) (g : G) :
    TensorProductLifting.dg (fun _ : Fin n => ζ) g ∈ Subgroup.center (GL (Fin n) A) := by
  refine Subgroup.mem_center_iff.2 fun x => Units.ext ?_
  rw [Units.val_mul, Units.val_mul, diagonalRep_const_eq_smul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

lemma tw_tw {A : Type} [CommRing A] (r : Rep n A) (a b : G → Aˣ) :
    TensorProductLifting.tw (TensorProductLifting.tw r a) b = TensorProductLifting.tw r fun g => a g * b g := by
  funext g
  refine Units.ext ?_
  rw [tw_val, tw_val, tw_val, smul_smul, Units.val_mul, mul_comm]

lemma tw_congr {A : Type} [CommRing A] {H : Subgroup G} (r : Rep n A) {a b : G → Aˣ} (h : ∀ g ∈ H, a g = b g) :
    ∀ g ∈ H, TensorProductLifting.tw r a g = TensorProductLifting.tw r b g := fun g hg => Units.ext (by rw [tw_val, tw_val, h g hg])

lemma iso_tw {A : Type} [CommRing A] {H : Subgroup G} {r r' : Rep n A} (a : G → Aˣ) (h : Iso H r r') :
    Iso H (TensorProductLifting.tw r a) (TensorProductLifting.tw r' a) := by
  obtain ⟨X, hX⟩ := h
  refine ⟨X, fun g hg => ?_⟩
  show TensorProductLifting.dg (fun _ : Fin n => a) g * r' g = X * (TensorProductLifting.dg (fun _ : Fin n => a) g * r g) * X⁻¹
  have c := Subgroup.mem_center_iff.1 (dg_const_mem_center a g) X
  rw [hX g hg]
  calc TensorProductLifting.dg (fun _ : Fin n => a) g * (X * r g * X⁻¹) = (TensorProductLifting.dg (fun _ : Fin n => a) g * X) * r g * X⁻¹ := by
        simp only [mul_assoc]
    _ = X * TensorProductLifting.dg (fun _ : Fin n => a) g * r g * X⁻¹ := by rw [c]
    _ = _ := by simp only [mul_assoc]

lemma irr_tw {A : Type} [Field A] {H : Subgroup G} {r : Rep n A} (a : G → Aˣ) (h : Irr H r) :
    Irr H (TensorProductLifting.tw r a) := fun V hV => h V fun g hg v hv => by
  have := V.smul_mem (((a g)⁻¹ : Aˣ) : A) (hV g hg v hv)
  rw [tw_val, Matrix.smul_mulVec, smul_smul] at this
  simpa using this

lemma red_tw (R : Rep n (Ol l)) (θ : G → (Ol l)ˣ) : red (TensorProductLifting.tw R θ) = TensorProductLifting.tw (red R) fun g => residueUnit₃ l (θ g) := by
  funext g
  refine Units.ext ?_
  rw [tw_val]
  ext i j
  simp [red, tw_val, residueUnit₃]

lemma isCh_of_isHom_of_sm {M : Fld} {a : G → (Ol l)ˣ} (hom : IsHom (Gal M) a) (s : Sm (Gal M) a) : TensorProductLifting.IsCh (Gal M) a := by
  obtain ⟨N, fN, hN⟩ := s
  refine ⟨hom, fun g₀ h₀ => ?_⟩
  have n : {g : G | g₀⁻¹ * g ∈ Gal N} ∈ nhds g₀ :=
    ((isOpen_Gal N).preimage (by fun_prop : Continuous fun g : G => g₀⁻¹ * g)).mem_nhds (by simp)
  refine (continuousWithinAt_const (b := ((a g₀ : Ol l) : Ql l))).congr_of_eventuallyEq ?_ (rfl)
  filter_upwards [mem_nhdsWithin_of_mem_nhds n, self_mem_nhdsWithin] with g hg hm
  have hm' : g₀⁻¹ * g ∈ Gal M := (Gal M).mul_mem ((Gal M).inv_mem h₀) hm
  have := hom g₀ h₀ _ hm'
  rw [mul_inv_cancel_left, hN _ hm' hg, mul_one] at this
  rw [this]

end tw
end DworkFamily.CharacterTwistImage
end
end
