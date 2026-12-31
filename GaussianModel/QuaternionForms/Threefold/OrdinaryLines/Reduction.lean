import GaussianModel.QuaternionForms.Threefold.OrdinaryLines.Defs
import GaussianModel.QuaternionForms.Threefold.OrdinaryLines.Independence
import GaussianModel.QuaternionForms.Threefold.Results
import GaussianModel.QuaternionForms.Zeros.Series.Theorems

noncomputable section
namespace QuaternionForms.Threefold
open GaussianFoundations.Laurent Walls Variety Set Function Products
open scoped ENNReal NNReal Polynomial

variable {B R R' ι ι' : Type} [NRing B] [NRing R] [NRing R'] [Fintype ι] [Fintype ι'] {Z Z' : Variety B R ι} {P : Variety B R' ι'} {i : ι} {x : R}

variable (Z i x) in
structure ActsAsVariable : Prop where
  fixed (g : 𝔖) : g • x = x
  act : Z.act x = .X i

theorem ActsAsVariable.map (h : ActsAsVariable Z i x) (π : Z.Hom P) : ActsAsVariable P (π.line i) (π.ring x) :=
  let ⟨g, _, e⟩ := π.act_ring
  ⟨fun g => by rw [← map_smul, h.fixed], by simp [e x (.of_fixed h.fixed), Act.smul_apply, h.fixed, h.act]⟩

theorem IsOrdinary.map (h : IsOrdinary Z i) (π : Z.Hom P) : IsOrdinary P (π.line i) := by
  obtain ⟨x, f, a, p, h⟩ := h
  obtain ⟨f, a⟩ := (ActsAsVariable.mk f a).map π
  refine ⟨_, f, a, π.param.2 ⟨x, p, rfl⟩, fun n ξ q => ?_⟩
  obtain ⟨a, r, rfl⟩ := π.param.1 q
  obtain ⟨p, rfl⟩ := h _ _ r
  exact ⟨p, (map_aeval ..).symm⟩

variable (Z i x) in
def Comparable : Prop := (∃ C : ℝ≥0, ∀ z, Z.depth i z ≤ C * z.len x) ∧ ∃ C : ℝ≥0, ∀ z : Pt R, z.len x ≤ C * Z.depth i z

theorem Comparable.map (h : Comparable Z i x) (π : Z.Hom P) : Comparable P (π.line i) (π.ring x) :=
  ⟨h.1.imp fun _ l z => π.depth_eq i z ▸ l _, h.2.imp fun _ l z => π.depth_eq i z ▸ l (z.comap π.ring)⟩

variable [Nontrivial B]

variable {y : Pt B} [y.IsAnchored]

end QuaternionForms.Threefold
