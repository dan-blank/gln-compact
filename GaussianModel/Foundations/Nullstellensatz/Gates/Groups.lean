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
theorem permute_mul (π π') : (permute (π * π') : Aut R) = permute π * permute π' := (permuteHom R).map_mul ..
theorem permute_inv (π) : (permute π⁻¹ : Aut R) = (permute π)⁻¹ := (permuteHom R).map_inv _

def along : Perm Site →* Perm Pt := .mk' (·.prodCongr (.refl _)) fun _ _ => rfl

@[simp] theorem along_apply (g) : along g p = (g p.1, p.2) := rfl
@[simp] theorem along_symm_apply (g) : (along g).symm p = (g.symm p.1, p.2) := rfl

namespace Within

theorem mono (h : Within S γ) (l : S ⊆ T) : Within T γ := ⟨fun x p n => h.1 x p (mt (@l _) n), fun x z => h.2 x fun p m => z p (l m)⟩

@[simp] theorem one : Within S (1 : Aut R) := by simp [Within]

theorem mul (h : Within S γ) (k : Within S δ) : Within S (γ * δ) := ⟨fun x p n => (h.1 _ p n).trans (k.1 x p n), fun x z => by simp [h.2 x z, k.2 x z]⟩

theorem inv (h : Within S γ) : Within S γ⁻¹ := ⟨fun x p n => by simpa using (h.1 (γ.symm x) p n).symm, fun x z => γ.symm_apply_eq.2 (h.2 x z).symm⟩

theorem conj (h : Within S γ) (g : Perm Site) : Within (g '' S) (permute (along g) * γ * (permute (along g))⁻¹) :=
  ⟨fun x p n => (h.1 _ _ (by simpa using n)).trans (by simp), fun x z => (congrArg (permute (along g)) (h.2 ((permute (along g)).symm x) fun p m => z (along g p) ⟨_, m, rfl⟩)).trans (by simp)⟩

theorem mul_apply (h : Within S γ) (k : Within Sᶜ δ) (x) : γ (δ x) = γ x + (δ x - x) := by
  rw [← h.2 (δ x - x) fun p m => by simp [k.1 x p (not_not.2 m)]]; simp

theorem commute (h : Within S γ) (k : Within Sᶜ δ) : Commute γ δ := LinearEquiv.ext fun x => by
  simp only [LinearEquiv.mul_apply, h.mul_apply k, k.mul_apply (δ := γ) (by simpa)]; abel

theorem apply_left (h : Within S γ) (k : Within Sᶜ δ) (m : p.1 ∈ S) : (γ * δ) x p = γ x p := by rw [h.commute k]; exact k.1 _ _ (not_not.2 m)

end Within

theorem within_permute (h : ∀ p, p.1 ∉ S → π p = p) : Within S (permute π : Aut R) :=
  ⟨fun x p n => congrArg x (π.symm_apply_eq.2 (h p n).symm), fun x z => Finsupp.ext <| π.surjective.forall.2 fun p => by
    rw [permute_apply, symm_apply_apply]
    by_cases e : π p = p
    exacts [by rw [e], by rw [z p (not_imp_comm.1 (h p) e), z _ (not_imp_comm.1 (h _) (π.injective.ne e))]]⟩

def negate (p : Pt) : Aut R := Module.reflection (x := single p 1) (f := 2 • lapply p) (by simp)

theorem negate_apply : negate p x q = if q = p then -x q else x q := by simp [negate, Module.reflection_apply, single_apply]; grind

@[simp] theorem negate_mul_self : (negate p * negate p : Aut R) = 1 := by ext; simp [negate_apply]; grind

variable {K L : Lin} {Θ : L.Sub (Unit ⊕ Unit)} {X : L.Sub Unit}

theorem comp_iff {A B C : L.Sub (Unit ⊕ Unit)} : (∀ x y z, Sum.elim x y ∈ A → Sum.elim y z ∈ B → Sum.elim x z ∈ C) ↔
    A.comap (.pull (Sum.elim 0 1)) ⊓ B.comap (.pull (Sum.elim 1 2)) ≤ (C.comap (.pull (Sum.elim 0 2)) : L.Sub (Fin 3)) := by
  have e (v : Fin 3 → L.M) (a b : Unit → Fin 3) : (Mat.pull (Sum.elim a b)).app v = Sum.elim (v ∘ a) (v ∘ b) := by ext (_ | _) <;> simp
  simp only [SetLike.le_def, mem_inf, mem_comap, e]
  exact ⟨fun h v m => h _ _ _ m.1 m.2, fun h x y z a b => @h ![x (), y (), z ()] ⟨a, b⟩⟩

namespace Represents
variable [Sited K] {Γ Γ' : Subgroup (Aut R)} {Θ : Aut R → K.Sub (Unit ⊕ Unit)} (h : Represents Γ Θ)
include h

theorem mono (l : Γ' ≤ Γ) : Represents Γ' Θ := ⟨fun a => h.iso (l a), fun a b => h.mul (l a) (l b), fun a => h.on (l a)⟩

theorem image [Sited L] (j : SitedFieldEmbedding K L) : Represents Γ fun γ => j (Θ γ) :=
  ⟨fun a => (h.iso a).hom _, fun a b => comp_iff.2 (by simpa using j.le_iff.2 (comp_iff.1 (h.mul a b))), fun a w => j.on (h.on a w)⟩

end Represents

variable [Sited K] {Θ : Aut R → K.Sub (Unit ⊕ Unit)} {X : Site → L.Sub Unit}

theorem Preserved.on [Sited L] {j : SitedFieldEmbedding K L} (h : Preserved Θ j X) (v) : On {v} (X v) := (on_iff (by simp)).2 fun g f => by rw [h.copy, f v rfl]

theorem Preserved.image [Sited L] {Ω : Lin} [Sited Ω] {j : SitedFieldEmbedding K L} (h : Preserved Θ j X) (σ : SitedFieldEmbedding L Ω) : Preserved Θ (σ.comp j) fun v => σ (X v) :=
  ⟨fun g v => by rw [← σ.map_perm, h.copy], fun v e => by simpa using congrArg (σ ·) (h.exchange v e), by simpa using h.rk_eq,
    fun v e => by simpa using congrArg (σ ·) (h.gate v e)⟩

end GaussianFoundations.Nullstellensatz.Gates
