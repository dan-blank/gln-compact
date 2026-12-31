import AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.Lemmas
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.Functoriality

open NumberField Filter RamanujanSelberg Topology
open GaussianFoundations.Motives (Qbar GalQ)
open Automorphic (IsChar)
open Automorphic.Curve (extend)

noncomputable section
namespace GeneralLinearForms.WeilForms.CharacterSeparation₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted
variable {E : Type} [Field E] [NumberField E] {M : Model} {F : Pre} {θ : M.Z →ₜ* F.W}

theorem proper_pos : IsProperMap (GaussianFoundations.Ideles.pos : IC E → ℝ) := isProperMap_iff_isCompact_preimage.2 ⟨GaussianFoundations.Ideles.continuous_pos, fun _ => GaussianFoundations.Ideles.instFacts.5⟩
theorem mem (h2 : St_hecke) {B : Subgroup (IC E)} (hB : IsClosed (B : Set (IC E))) {c : IC E} (h : ∀ χ : IC E →ₜ* Circle, (∀ b ∈ B, χ b = 1) → χ c = 1) : c ∈ B := by
  by_contra n
  obtain ⟨χ, a, b⟩ := h2.1 (IC E) (MonoidHom.mk' (fun c => .ofAdd (GaussianFoundations.Ideles.pos c)) GaussianFoundations.Ideles.pos_mul) B proper_pos (fun t => ⟨_, GaussianFoundations.Ideles.pos_real t⟩) hB
    (by simp [commutator_eq_bot]) c n
  exact a (h χ b)

theorem ext (h2 : St_hecke) {c c' : IC E} (h : ∀ χ : IC E →ₜ* Circle, χ c = χ c') : c = c' :=
  div_eq_one.1 (Subgroup.mem_bot.1 (mem h2 (B := ⊥) isClosed_singleton fun χ _ => by rw [map_div, h, div_self']))

theorem ext' (h2 : St_hecke) {c c' : IC E} (h : ∀ χ : IC E →ₜ* Circle, (χ c : ℂ) = χ c') : c = c' := ext h2 fun χ => Circle.ext (h χ)

theorem wa (h2 : St_hecke) (M : Model) (χ : IC E →ₜ* Circle) : IsWeaklyAutomorphic (heckeCharacterSystem χ) :=
  have ⟨Y, h, _⟩ := ((h2.2 E).2 χ).2.1
  (((liftingCondition M).rules E).1.sat Y _ h).1

variable (T : Tied M F θ) {i : E →+* Qbar} {y : M.Z} (hy : ∀ a, M.gal y (M.ε E a) = i a)
include T hy
end GeneralLinearForms.WeilForms.CharacterSeparation₂
