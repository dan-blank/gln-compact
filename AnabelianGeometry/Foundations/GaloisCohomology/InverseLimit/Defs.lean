import Mathlib
import AnabelianGeometry.Foundations.GaloisCohomology.CrossedHomomorphisms.Defs

namespace PadicSections
namespace G

structure FiniteModuleLimit (D : Type) [Group D] [TopologicalSpace D] (A : Type) [AddCommGroup A]
    [DistribMulAction D A] [TopologicalSpace A] where
  I : Type
  [pre : Preorder I]
  [dir : IsDirected I (· ≤ ·)]
  [ne : Nonempty I]
  X : I → Type
  [grp : ∀ a, AddCommGroup (X a)]
  [fin : ∀ a, Finite (X a)]
  [act : ∀ a, DistribMulAction D (X a)]
  stab_open : ∀ a (x : X a), IsOpen {g : D | g • x = x}
  p : ∀ a, A →+ X a
  p_smul : ∀ a (g : D) (m : A), p a (g • m) = g • p a m
  t : ∀ a b, a ≤ b → X b →+ X a
  t_smul : ∀ a b (h : a ≤ b) (g : D) (x : X b), t a b h (g • x) = g • t a b h x
  t_surj : ∀ a b (h : a ≤ b), Function.Surjective (t a b h)
  t_p : ∀ a b (h : a ≤ b) (m : A), t a b h (p b m) = p a m
  sep : ∀ m : A, (∀ a, p a m = 0) → m = 0
  lim : ∀ x : (∀ a, X a), (∀ a b (h : a ≤ b), t a b h (x b) = x a) → ∃ m : A, ∀ a, p a m = x a
  top : IsTopologicalAddGroup A
  nhds0 : (nhds (0 : A)).HasBasis (fun _ : I => True) (fun a => {m : A | p a m = 0})

attribute [instance] FiniteModuleLimit.pre FiniteModuleLimit.dir FiniteModuleLimit.ne FiniteModuleLimit.grp FiniteModuleLimit.fin FiniteModuleLimit.act

namespace FiniteModuleLimit

instance topX {D : Type} [Group D] [TopologicalSpace D] {A : Type} [AddCommGroup A]
    [DistribMulAction D A] [TopologicalSpace A] (L : FiniteModuleLimit D A) (a : L.I) :
    TopologicalSpace (L.X a) := ⊥

end FiniteModuleLimit

end G
end PadicSections
