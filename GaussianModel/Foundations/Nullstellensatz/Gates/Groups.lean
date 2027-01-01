import GaussianModel.Foundations.Statement.Nullstellensatz.Gates

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Gates
open Galois Equiv Finsupp Lin.Sub

variable {R : Type} [Field R] {γ δ : Aut R} {S T : Set Site} {p q r : Pt} {π : Perm Pt} {x : Pt →₀ R}

@[simp] theorem permute_apply : permute π x p = x (π.symm p) := rfl
@[simp] theorem permute_symm_apply : (permute π).symm x p = x (π p) := rfl

variable (R) in
def permuteHom : Perm Pt →* Aut R := .mk' permute fun _ _ => by ext; rfl

@[simp] theorem permute_one : permute 1 = (1 : Aut R) := (permuteHom R).map_one
def along : Perm Site →* Perm Pt := .mk' (·.prodCongr (.refl _)) fun _ _ => rfl

@[simp] theorem along_apply (g) : along g p = (g p.1, p.2) := rfl
@[simp] theorem along_symm_apply (g) : (along g).symm p = (g.symm p.1, p.2) := rfl

namespace Within

theorem mono (h : Within S γ) (l : S ⊆ T) : Within T γ := ⟨fun x p n => h.1 x p (mt (@l _) n), fun x z => h.2 x fun p m => z p (l m)⟩

@[simp] theorem one : Within S (1 : Aut R) := by simp [Within]

theorem mul (h : Within S γ) (k : Within S δ) : Within S (γ * δ) := ⟨fun x p n => (h.1 _ p n).trans (k.1 x p n), fun x z => by simp [h.2 x z, k.2 x z]⟩

theorem inv (h : Within S γ) : Within S γ⁻¹ := ⟨fun x p n => by simpa using (h.1 (γ.symm x) p n).symm, fun x z => γ.symm_apply_eq.2 (h.2 x z).symm⟩

theorem mul_apply (h : Within S γ) (k : Within Sᶜ δ) (x) : γ (δ x) = γ x + (δ x - x) := by
  rw [← h.2 (δ x - x) fun p m => by simp [k.1 x p (not_not.2 m)]]; simp

end Within

def negate (p : Pt) : Aut R := Module.reflection (x := single p 1) (f := 2 • lapply p) (by simp)

theorem negate_apply : negate p x q = if q = p then -x q else x q := by simp [negate, Module.reflection_apply, single_apply]; grind

@[simp] theorem negate_mul_self : (negate p * negate p : Aut R) = 1 := by ext; simp [negate_apply]; grind

variable {K L : Lin} {Θ : L.Sub (Unit ⊕ Unit)} {X : L.Sub Unit}

namespace Represents
variable [Sited K] {Γ Γ' : Subgroup (Aut R)} {Θ : Aut R → K.Sub (Unit ⊕ Unit)} (h : Represents Γ Θ)
include h

theorem mono (l : Γ' ≤ Γ) : Represents Γ' Θ := ⟨fun a => h.iso (l a), fun a b => h.mul (l a) (l b), fun a => h.on (l a)⟩

end Represents

variable [Sited K] {Θ : Aut R → K.Sub (Unit ⊕ Unit)} {X : Site → L.Sub Unit}

end GaussianFoundations.Nullstellensatz.Gates
