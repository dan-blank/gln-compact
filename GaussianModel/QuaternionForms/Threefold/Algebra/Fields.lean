import GaussianModel.QuaternionForms.Threefold.Algebra.Form

noncomputable section
namespace QuaternionForms
open Walls Circles Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal Quaternion

variable {B B' B'' R R' R'' ι ι' ι'' : Type} [NRing B] [NRing R] [Fintype ι] [NRing B'] [NRing R'] [Fintype ι'] [NRing B''] [NRing R''] [Fintype ι'']

def Walls.Circles.Rotates (y' : Pt B') (β : B →ᵣ B') (θ : ℍ ≃ₐ[ℝ] ℍ) : Prop :=
  ∀ {y : Pt B} [y.IsAnchored] {a : Symbol y} {b : Symbol y'}, a.SymbolExtends β b → θ (value y a.circ) = value y' b.circ

open Classical in
@[irreducible] def Pt.rot (y : Pt B') (β : B →ᵣ B') : ℍ ≃ₐ[ℝ] ℍ := if Rotates y β .refl then .refl else epsilon (Rotates y β)

variable {y : Pt B} {y' : Pt B'} {y'' : Pt B''} [y.IsAnchored] [y'.IsAnchored] [y''.IsAnchored]

namespace Walls.Circles

theorem exists_rotates (β : B →ᵣ B') : ∃ θ, Rotates y' β θ := by
  by_cases i : (y'.comap β).IsAnchored
  swap
  · exact ⟨.refl, fun {y j a b} ⟨_, p, _⟩ => (i (by rwa [← p.base, p.point])).elim⟩
  obtain ⟨θ, e⟩ := exists_automorphism {x | ∃ (a : Symbol (y'.comap β)) (b : Symbol y'), a.SymbolExtends β b ∧ x = (-1 / 2 : ℝ) • (value _ a.circ, value _ b.circ)}
    (by rintro _ ⟨a, b, h, rfl⟩ _ ⟨c, d, k, rfl⟩; exact ⟨_, _, h.mul k, by simp [isValue.mul]⟩)
    (by rintro _ ⟨a, b, h, rfl⟩; exact congrArg ((-1 / 2 : ℝ) * ·) ((isValue.trace a).trans ((isValue.trace b).trans h.Γ_eq).symm))
  refine ⟨θ, fun {y _ a b} h => ?_⟩
  obtain rfl : y'.comap β = y := let ⟨_, p, _⟩ := h; p.base ▸ p.point
  simpa using e _ ⟨a, b, h, rfl⟩

theorem rotates (β : B →ᵣ B') {a : Symbol y} {b : Symbol y'} (k : a.SymbolExtends β b) : y'.rot β (value y a.circ) = value y' b.circ := by
  unfold Pt.rot
  split_ifs with h
  exacts [h k, Classical.epsilon_spec (exists_rotates (y' := y') β) k]

omit [y.IsAnchored] [y'.IsAnchored] in
theorem Symbol.exists_le [HasConst B'] {β : B →ᵣ B'} (e : y'.comap β = y) (a : Symbol y) : ∃ b : Symbol y', a.SymbolExtends β b := by
  obtain ⟨R, _, P, π, rfl, -⟩ := a.V.Z.exists_baseChange β (.refl _)
  exact ⟨_, ⟨P⟩, ⟨π, rfl, e⟩, rfl, rfl⟩

end Walls.Circles

namespace Pt

@[simp] theorem rot_id : y.rot (.id B) = .refl := by
  rw [rot, ite_eq_left]
  intro z _ a b h
  obtain rfl : y = z := let ⟨_, p, _⟩ := h; (congrArg y.comap p.base).symm.trans p.point
  rw [h.circ_eq]
  rfl

theorem rot_comp [HasConst B'] [HasConst B''] {β : B →ᵣ B'} {β' : B' →ᵣ B''} (e : y'.comap β = y) (e' : y''.comap β' = y') {a} (m : a ∈ y.algebra) :
    y''.rot (β'.comp β) a = y''.rot β' (y'.rot β a) := by
  unfold algebra at m
  refine Algebra.adjoin_le (S := (y''.rot (β'.comp β)).toAlgHom.equalizer ((y'.rot β).trans (y''.rot β')).toAlgHom) (range_subset_iff.2 fun a => ?_) m
  obtain ⟨b, h⟩ := a.exists_le e
  obtain ⟨c, k⟩ := b.exists_le e'
  refine (rotates _ ?_).trans ((congrArg (y''.rot β') (rotates β h)).trans (rotates β' k)).symm
  obtain ⟨P, p, d, rfl⟩ := h
  obtain ⟨Q, q, n, rfl⟩ := k
  have b : (q.hom.comp p.hom).base = β'.comp β := congrArg₂ NHom.comp q.base p.base
  exact Symbol.le_of (a' := (a.pull p d).pull q n) ⟨_, b, (congrArg y''.comap b).trans (by rw [← comap_comap, e', e])⟩ (n.trans d) (map_comap _ _ _) rfl rfl rfl

end Pt

namespace Variety
variable {Z : Variety B R ι} {P : Variety B' R' ι'} (π : Z.Hom P) (e : y'.comap π.base = y) (s : Surjective π.line) {c : Multiset (Form (Z.space y))}
include s

theorem Hom.Ω_map {φ f g} (t : Tests (Z.coords y) φ (.mul f g ::ₘ c)) :
    P.Ω y' (c.map (.comap (π.map e))) (φ ∘ π.map e) (f ∘ π.map e) (g ∘ π.map e) = y'.rot π.base (Z.Ω y c φ f g) := by
  simp only [Ω_eq]
  exact (rotates (a := symbol Z t) π.base ⟨(⟨P⟩ : Var y'), ⟨π, rfl, e⟩, (Fintype.card_of_bijective ⟨π.line.2, s⟩).symm, rfl⟩).symm

end Variety
end QuaternionForms
