import GaussianModel.Foundations.Laurent.Transport.Defs
import GaussianModel.Foundations.CompactLieGroups.Defs

noncomputable section
namespace GaussianFoundations.Laurent
open Ser GaussianFoundations.Lie

section
variable {F : Type} [OpField F] {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G] (Y : Cover (Ser F) G)

def Cover.Unramified : Prop := ∃ (F' : Type) (_ : OpField F') (φ : F →ₒ F'), Y.image (map φ) ≋ 1

structure Cover.StronglyConnected : Prop where
  meromorphic : Y.Meromorphic
  out {F' : Type} [OpField F'] (φ : F →ₒ F') {n : ℕ} : n ≠ 0 → ((Y.image (expand n)).image (map φ)).Connected

structure Cover.GaussFacts (D : ℝ) : Prop where
  gauss {F' : Type} [OpField F'] (φ : F →ₒ F') {Γ : Subgroup G} {B : Set G} {a b : Frame} {X : Ser F} {X' : Ser F'} {r r' : ℝ} :
    Y.HasGroup Γ → IsOpen B → (∀ g g', ∃ x ∈ Γ, g * x * g' ∈ B) → (a, X) ⫫ (b, X') → X ∉ Val r → X' ∉ Val r' →
      map φ (Y a b B * X) * X' ∉ Val (r + r' + 2 * D) ∧ map φ (X * Y a b B) * X' ∉ Val (r + r' + 2 * D) ∧
      X' * map φ (Y a b B * X) ∉ Val (r + r' + 2 * D) ∧ X' * map φ (X * Y a b B) ∉ Val (r + r' + 2 * D)
  coset {F' : Type} [OpField F'] (φ : F →ₒ F') {H : Subgroup G} [IsClosed (H : Set G)] {s : Frame →[Sym] Label (Ser F') (G ⧸ H)}
    {T : Set (G ⧸ H)} (a : Frame) {X : Ser F} {r : ℝ} :
    Y.Connected → (Y.image (map φ)).IsSection s → IsOpen T → T.Nonempty → s a T * map φ X ∈ Val (r + 3 * D) → X ∈ Val r

end

class Gauss : Prop where
  out {F : Type} [OpField F] {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G] {Y : Cover (Ser F) G} {D : ℝ} :
    Y.Poles D → Y.GaussFacts D

end GaussianFoundations.Laurent
