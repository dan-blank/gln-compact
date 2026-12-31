import ArtinConjecture.SolubleLayers.CharacterMainConjecture.DeepCyclotomicTwists.Period
noncomputable section
namespace ArtinSoluble.C.Deep
open Filter Topology IsUltrametricDist PadicHodge.G
open PadicHodge hiding io
open scoped Nat
variable {p : ℕ} [hp : Fact p.Prime] {j k c c' : ℕ} {x y t : BdRPlus p} {r r' : ℝ} {F : Subfield (Qp p)} {a b : Qp p} {N : Subgroup (Γ p)}
attribute [local irreducible] Bd
open P (toPadicComplex₂)
open P.DeRhamPeriods₂ (mem_of_eq)

variable (t F) in
def HasTruncatedCoefficient : ℕ → BdRPlus p → Qp p → Prop
  | 0, x, a => a ∈ F ∧ thD p x = toPadicComplex₂ a
  | j + 1, x, a => ∃ b ∈ F, ∃ y, x = fD p b + t * y ∧ HasTruncatedCoefficient j y a

theorem co_poly {α : ℕ → Qp p} (h : ∀ i, α i ∈ F) : HasTruncatedCoefficient t F j (∑ i ∈ .range (j + 1), fD p (α i) * t ^ i) (α j) := by
  induction j generalizing α with
  | zero => exact ⟨h 0, by simp [theta_fD_eq_toCp]⟩
  | succ j ih =>
    exact ⟨_, h 0, _, by rw [Finset.sum_range_succ', add_comm]; simp [Finset.mul_sum, pow_succ', mul_left_comm], ih fun i => h (i + 1)⟩

theorem co_zero : HasTruncatedCoefficient t F j 0 0 := by simpa using co_poly fun _ => F.zero_mem

namespace HasTruncatedCoefficient

theorem add : ∀ {j x y}, HasTruncatedCoefficient t F j x a → HasTruncatedCoefficient t F j y b → HasTruncatedCoefficient t F j (x + y) (a + b)
  | 0, _, _, h, k => ⟨add_mem h.1 k.1, by rw [map_add, map_add, h.2, k.2]⟩
  | _ + 1, _, _, ⟨_, m, _, e, h⟩, ⟨_, n, _, f, k⟩ => ⟨_, add_mem m n, _, by rw [e, f, map_add]; ring, add h k⟩

theorem smul (hb : b ∈ F) : ∀ {j x}, HasTruncatedCoefficient t F j x a → HasTruncatedCoefficient t F j (fD p b * x) (b * a)
  | 0, _, h => ⟨mul_mem hb h.1, by rw [map_mul, map_mul, h.2, theta_fD_eq_toCp]⟩
  | _ + 1, _, ⟨_, m, _, e, h⟩ => ⟨_, mul_mem hb m, _, by rw [e, map_mul]; ring, smul hb h⟩

theorem sum {ι : Type} {x : ι → BdRPlus p} {a : ι → Qp p} (s : Finset ι) (h : ∀ i, HasTruncatedCoefficient t F j (x i) (a i)) : HasTruncatedCoefficient t F j (∑ i ∈ s, x i) (∑ i ∈ s, a i) :=
  Finset.sum_hom_rel co_zero fun i _ _ => (h i).add

theorem gal (T : IsFontaineElement t) (g : Γ p) {F' : Subfield (Qp p)} (le : ∀ a ∈ F, g a ∈ F') (he : (epsL g).1 ∈ F') :
    ∀ {j x}, HasTruncatedCoefficient t F j x a → HasTruncatedCoefficient t F' j (σDp g x) ((epsL g).1 ^ j * g a)
  | 0, _, h => by rw [pow_zero, one_mul]; exact ⟨le _ h.1, by rw [thetaBdR_galois, h.2, P.galois_toCp_comm]⟩
  | _ + 1, _, ⟨_, m, _, e, h⟩ => by
    rw [pow_succ', mul_assoc]
    exact ⟨_, le _ m, _, by rw [e, map_add, map_mul, T.σ, galois_algClosureToBdRPlus]; ring, (gal T g le he h).smul he⟩

end HasTruncatedCoefficient

variable (T : IsFontaineElement t)
include T

end ArtinSoluble.C.Deep
