import ArtinConjecture.SolubleLayers.Lagrangians.Heisenberg
import ArtinConjecture.SolubleLayers.Lagrangians.HermitianTensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.T.Weil
open Finset Module
open scoped Classical
variable {F R W V E Ω : Type} [Field F] [StarRing F] [Fintype F] [Quad F] [CommRing R]
  [AddCommGroup W] [Module F W] [Herm F W] [Fintype W] [AddCommGroup V] [Module F V] [Herm F V] [Fintype V]
  [AddCommGroup E] [Module F E] [Herm F E] [Fintype E] [AddCommGroup Ω] [Module R Ω]
  {Ω' : Type} [AddCommGroup Ω'] [Module R Ω'] {ψ : Psi F R}
open TensorProduct

instance : Herm F F := ⟨fun x y => x * star y, fun _ _ _ => add_mul .., fun _ _ _ => mul_assoc .., by simp [mul_comm],
  fun x h => by simpa using h 1⟩
@[simp] lemma form_line (x y : F) : ⟪x, y⟫ = x * star y := rfl
instance : Herm F (V × W) := ⟨fun x y => ⟪x.1, y.1⟫ + ⟪x.2, y.2⟫, fun _ _ _ => by simp; ring, fun _ _ _ => by simp; ring, by simp,
  fun x h => Prod.ext (Herm.nondeg (F := F) _ fun y => by simpa using h (y, 0)) (Herm.nondeg (F := F) _ fun y => by simpa using h (0, y))⟩
@[simp] lemma form_prod (x y : V × W) : ⟪x, y⟫ = ⟪x.1, y.1⟫ + ⟪x.2, y.2⟫ := rfl

def Uni.prod : Uni F V × Uni F W →* Uni F (V × W) :=
  .mk' (fun g => ⟨g.1.1.prodCongr g.2.1, fun x y => by simp⟩) fun _ _ => rfl
@[simp] lemma Uni.prod_apply (g : Uni F V × Uni F W) (x : V × W) : (Uni.prod g).1 x = (g.1.1 x.1, g.2.1 x.2) := rfl
def block : Uni F V × unitary F →* Uni F (V × F) := Uni.prod.comp (.prodMap (.id _) (scal F))
@[simp] lemma block_apply (g : Uni F V × unitary F) (x : V × F) : (block g).1 x = (g.1.1 x.1, g.2.1 * x.2) := rfl
variable (V) in
def refl : unitary F →* Uni F (V × F) := block.comp (.inr _ _)
@[simp] lemma refl_apply (t : unitary F) (x : V × F) : (refl V t).1 x = (x.1, t.1 * x.2) := rfl

namespace Heis
def fst (K : Heis (E × W) Ω ψ) : Heis E Ω ψ := ⟨fun x => K.ρ (x, 0), K.zero, fun x y => by simp [K.mul]⟩
def snd (K : Heis (E × W) Ω ψ) : Heis W Ω ψ := ⟨fun x => K.ρ (0, x), K.zero, fun x y => by simp [K.mul]⟩
variable (H : Heis E Ω ψ) (H' : Heis W Ω' ψ)
def tensor : Heis (E × W) (Ω ⊗[R] Ω') ψ := ⟨fun x => TensorProduct.map (H.ρ x.1) (H'.ρ x.2), by simp, fun x y => by
  rw [← TensorProduct.map_mul, H.mul, H'.mul, map_smul_left, map_smul_right, smul_smul, ← AddChar.map_add_eq_mul]; rfl⟩
end Heis
end ArtinSoluble.T.Weil
