import GaussianModel.FormsAsCovers.Sheaf.Pigeonhole.BlockMatching
import GaussianModel.FormsAsCovers.Sheaf.ZeroEstimate.Main

noncomputable section

namespace FormsAsCovers.Sheaf.Pigeon

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set Filter
open scoped Pointwise

variable {K F : Type} [OpField K] [OpField F] [Consts K F] {e l b b' : ℕ} {μ δ : ℝ} {N : Set F} {x y : F}

theorem apart_move (J : GaussianFoundations.Site ↪ GaussianFoundations.Site) : x ⫫ y → move J x ⫫ move J y := fun ⟨_, a, b⟩ =>
  (lies_move J a).apart (lies_move J b) (disjoint_image_of_injective J.injective disjoint_compl_right)

def slot (l b : ℕ) (k : ℕ × ℕ) : ℕ × ℕ := (k.1 + l, k.2 * 2 ^ l + b % 2 ^ l)

theorem slot_injective : (slot l b).Injective := fun _ _ h => by simpa [slot, Prod.ext_iff] using h
variable (r : Ray K F e μ δ)

def block (p : 0 ≤ δ) (l b : ℕ) : Ray K F e (μ / 2 ^ (e * l)) δ where
  V k := od '' r.V (slot l b k)
  one_mem _ := ⟨1, r.one_mem _, map_one _⟩
  finite _ := (r.finite _).image _
  trivial := (r.trivial.preimage (slot_injective (l := l) (b := b)).injOn).subset fun k n z => n (by simp [z, singleton_one])
  apart _ _ n := forall_mem_image.2 fun x a => forall_mem_image.2 fun y b => apart_move _ (r.apart (slot_injective.ne n) x a y b)
  rich {j k} h := by
    have := excess_image_oddEmbedding (K := K) (Λ := μ / 2 ^ (e * (j + l))) (r.finite (slot l b (j, k))) finite_empty
    rw [image_empty] at this
    rw [div_div, ← pow_add, ← mul_add, add_comm l, this]
    refine le_trans (by gcongr <;> simp) (r.rich ?_)
    have := Nat.mod_lt b (Nat.two_pow_pos l)
    rw [pow_add]; dsimp only; linarith [Nat.mul_le_mul_right (2 ^ l) (show k + 1 ≤ _ from h)]

variable (p : 0 ≤ δ)

def site : ℕ → GaussianFoundations.Site ↪ GaussianFoundations.Site
  | 0 => GaussianFoundations.TestsBoundedBy.even
  | b + 1 => (site b).trans GaussianFoundations.TestsBoundedBy.odd

def power (N : Set F) (k : ℕ) : Set F := ((List.range k).map fun b => move (site b) '' N).prod

def factor (N : Set F) (l b : ℕ) : Set F := ev '' (move (site b) '' N) * (block r p l b).prod

end FormsAsCovers.Sheaf.Pigeon
