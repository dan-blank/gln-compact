import GaussianModel.SteinbergForms.FilledFibre.FractionOperators.GeneralSections

noncomputable section
namespace SteinbergForms.Filling.Stage
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop
variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {a b c p U G : Bop K} {θ ε δ η : ℝ} {R S Z : Set Site} {X α : Type} [Fintype α]

def mix (π z : α → Bop K) : Bop K := ∑ j, π j * z j

structure Blocks (S : Set Site) (π : α → Bop K) : Prop extends Orth π where
  «on» (j) : (π j).On S

variable {π x z : α → Bop K}

namespace Blocks
variable (o : Blocks S π)
include o

theorem deep (h : ∀ j, Deep θ (z j)) : Deep θ (mix π z) := .sum fun j _ => (o.proj j).deep.mul (h j)
theorem on_sum : (∑ j, π j).On S := .sum fun j _ => o.on j

end Blocks

structure Trivial (Z : Set Site) (J t : X → Bop K) (U : Bop K) (δ η : ℝ) where
  gen : Bop K
  inv : X → Bop K
  on_jets : ∀ x, (J x).On Z
  on_frame : ∀ x, (t x).On Z
  on_unit : U.On Z
  on_gen : gen.On Z
  on_inv : ∀ x, (inv x).On Z
  proj : IsProj U
  nonneg : 0 ≤ δ
  deep_frame : ∀ x, Deep 0 (t x)
  deep_gen : Deep 0 gen
  deep_inv : ∀ x, Deep (-δ) (inv x)
  mul_frame : ∀ x, J x * t x = t x
  gen_mul : gen * U = gen
  mul_inv : ∀ x, U * inv x = inv x
  left : ∀ x, (U - inv x * (t x * gen)).rank ≤ η
  right : ∀ x, (J x - t x * gen * inv x).rank ≤ η

namespace Trivial
variable {J t : X → Bop K} (τ : Trivial Z J t U δ η)

@[simps] def comap {Y : Type} (f : Y → X) : Trivial Z (fun y => J (f y)) (fun y => t (f y)) U δ η :=
  ⟨τ.gen, fun y => τ.inv (f y), fun _ => τ.on_jets _, fun _ => τ.on_frame _, τ.on_unit, τ.on_gen, fun _ => τ.on_inv _, τ.proj, τ.nonneg,
    fun _ => τ.deep_frame _, τ.deep_gen, fun _ => τ.deep_inv _, fun _ => τ.mul_frame _, τ.gen_mul, fun _ => τ.mul_inv _, fun _ => τ.left _, fun _ => τ.right _⟩

theorem rank_sub {x} (h : J x * a = a) : (a - t x * τ.gen * (τ.inv x * a)).rank ≤ η := by
  simpa only [sub_mul, h, mul_assoc] using (rank_mul_le_left _ a).trans (τ.right x)

theorem near {x y} {m : Bop K} {B : ℝ} (h : Small θ ε (t y - m * t x)) (k : Small θ ε (b - m * a)) (j : J x * a = a) (d : Deep (-B) a) (l : 0 ≤ B) :
    Small (θ - 2 * δ - B) (2 * (ε + η)) (τ.inv y * b - τ.inv x * a) := by
  have n := τ.nonneg
  have A := k.mul_left (θ := θ - 2 * δ - B) (τ.deep_inv y)
  have C := ((h.mul_right (θ := θ) τ.deep_gen).mul_left (θ := θ - δ) (τ.deep_inv y)).mul_right (θ := θ - 2 * δ - B) ((τ.deep_inv x).mul d le_rfl)
  refine (((A.sub C).add (small_of_rank ((rank_mul_le_right (τ.inv y * m) _).trans (τ.rank_sub j)))).sub
    (small_of_rank ((rank_mul_le_left _ (τ.inv x * a)).trans (τ.left y)))).mono.of_eq ?_
  rw [sub_mul U, ← mul_assoc U, τ.mul_inv]; noncomm_ring

end Trivial

end SteinbergForms.Filling.Stage
