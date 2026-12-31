import GaussianModel.QuaternionForms.Walls.Defs

noncomputable section
namespace QuaternionForms.Threefold
open Walls Variety Set MeasureTheory
open scoped ContDiff Quaternion

variable (E : Type) [VField E]

structure Curve where
  {R ι : Type}
  [ring : NRing R]
  [lines : Fintype ι]
  Z : Variety (𝒪 E) R ι
  U : Set (Z.space (.ground E))
  c : Multiset (Form (Z.space (.ground E)))
  w : Z.space (.ground E) → ℝ
  isRegion : IsRegion (Z.coords _) U
  card : c.card + 1 = Fintype.card ι
  positive : IsCut (Z.coords _) c U
  hessians : AreHessians (Z.coords _) c U
  smooth_weight : SmoothOn (Z.coords _) w U
  weight_nonneg : ∀ x ∈ U, 0 ≤ w x
  energy_weight (φ) : IsTest φ → tsupport φ ⊆ U → Z.inter _ φ (.sq w ::ₘ c) = 0

attribute [instance] Curve.ring Curve.lines

namespace Curve
variable {E} (Y : Curve E)

abbrev Fn : Type := Y.Z.space (.ground E) → ℝ

def Γ (φ f g : Y.Fn) : ℝ := Y.Z.inter _ (φ * Y.w) (.mul f g ::ₘ Y.c)

end Curve

variable {E} in
structure Product {n : ℕ} (Y : Fin n → Curve E) where
  {R ι : Type}
  [ring : NRing R]
  [lines : Fintype ι]
  Z : Variety (𝒪 E) R ι
  π (j) : (Y j).Z.Hom Z
  isProduct : IsProduct π
  base (j) : (π j).base = .id _
  map (j) : Z.space (.ground E) → (Y j).Z.space (.ground E)
  coe_map (j x) : (map j x).1 = x.1.comap (π j).ring

attribute [instance] Product.ring Product.lines

variable {E} in
def Product.inter {n : ℕ} {Y : Fin n → Curve E} (P : Product Y) (φ : ∀ j, (Y j).Fn) (q : Fin n → Form (P.Z.space (.ground E))) : ℝ :=
  P.Z.inter _ (∏ j, (φ j * (Y j).w) ∘ P.map j) (Finset.univ.val.map q + ∑ j, (Y j).c.map (.comap (P.map j)))

variable {E} in
def Product.integral {n : ℕ} {Y : Fin n → Curve E} (P : Product Y) (q : Fin n → Form (P.Z.space (.ground E)))
    (Φ : (∀ j, (Y j).Z.space (.ground E)) → ℝ) : ℝ :=
  P.Z.inter _ (fun x => Φ (P.map · x) * ∏ j, (Y j).w (P.map j x)) (Finset.univ.val.map q + ∑ j, (Y j).c.map (.comap (P.map j)))

end QuaternionForms.Threefold
