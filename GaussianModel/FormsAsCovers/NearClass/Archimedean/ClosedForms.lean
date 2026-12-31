import GaussianModel.FormsAsCovers.NearClass.Archimedean.LocalToSheaf
import GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.Main

namespace FormsAsCovers.Near.Arch

open Tests Space Sheaves Filter Topology Finset Infinity Infinity.Norm Setup
open MvPolynomial (X)

noncomputable section

variable {P κ : Type} [Fintype κ] {Y : Space P} {n : ℕ} {F : Setup Y} (A : Norm.Atlas n F.toFibre) (m : ℕ) (τ W D : P → ℝ) (u : κ → P → ℝ)

def trim (z W D : P → ℝ) (l : ℕ) : P → ℝ := D ⊓ (((2 * l + 4 : ℝ) • z - W) ⊔ 0)

structure Patches (P : Type) where
  (c r : ℕ → ℝ)
  (w e G : ℕ → P → ℝ)
  Θ : ℕ → Poly P

def Patches.cycle (π : Patches P) (D : P → ℝ) (i : ℕ) : Poly P := X (π.w i * (D ⊓ π.e i)) * π.Θ i

def Patches.upto (π : Patches P) (D : P → ℝ) (N : ℕ) : Poly P := ∑ i ∈ range N, π.c i • π.cycle D i

structure Expansion (π : Patches P) where
  R : ℕ → ℝ
  one_le (l) : 1 ≤ R l
  d : ℕ → F.coords
  d_eq (l) : F.z * (d l).1 = trim F.z W D l
  sized (l) : Sized (d l) (R l)
  f : ℕ → F.coords
  abs_le (i p) : |(f i).1 p| ≤ 1
  dom (i l) : F.Dom (π.r i * R l) (trim F.z W D l * (f i).1 - π.w i * (trim F.z W D l ⊓ π.e i))
  escape (i U) : IsFinite F τ U → A.Escapes W U → ∀ᶠ p in F.near F.z U, (f i).1 p = 0 ∧ π.e i p = 0
  h : Point n → ℕ → Fn n
  θ : Point n → ℕ → ExteriorFockSpace (Idx n)
  patch : ∀ x ∈ A.points W, ∀ i, (θ x i = 0 ∧ Around A x fun p _ => (f i).1 p = 0 ∧ π.e i p = 0) ∨
    HasForm A x (m + 1) (π.Θ i) (θ x i) ∧ |(h x i).1 x| ≤ 1 ∧ Around A x fun p y => (f i).1 p = (h x i).1 y
  length : ∀ x ∈ A.points W, ∀ i, A.JetLE x (m + 1) (0, (times x (h x i) (θ x i)).2) (π.r i)
  edge (i) : ∀ ε > 0, ∀ᶠ l : ℕ in atTop, ∀ x ∈ A.points (π.G i ⊓ (W - (l : ℝ) • F.z)), Size (A.short x) (2 * (m + 1)) (θ x i) ε
  decays_between_cutoffs : ∀ ε > 0, ∀ᶠ l : ℕ in atTop, ∀ i, ∀ x ∈ A.points (W - (l : ℝ) • F.z), Size (A.short x) (2 * (m + 1)) (θ x i) (π.r i * (ε / R l)) ∨
    Around A x fun p _ => (f i).1 p = π.w i p ∧ (π.w i p ≠ 0 → D p ≤ π.e i p)
  closed (i) : ∀ ε > 0, ∀ᶠ l : ℕ in atTop, ∀ x ∈ A.points (W - (l : ℝ) • F.z), A.JetLE x (m + 1) (0, (times x (h x i) (θ x i)).2) (ε / R l)
  η : Point n → Jet n
  limit : A.Limit W (m + 1) η
  decays : ∀ ε > 0, ∀ᶠ l : ℕ in atTop, ∀ x ∈ A.points (W - (l : ℝ) • F.z), A.JetLE x (m + 1) (η x) (ε / R l)
  B : ℝ
  nonneg : 0 ≤ B
  bounded : ∀ x ∈ A.points W, Size (A.short x) (2 * (m + 1)) (η x).1 B
  base : ∀ x ∈ A.points W, ∃ (β : κ → Fn n) (w : κ → ExteriorFockSpace (Idx n)),
    (∀ k, Size (A.short x) (2 * (m + 1)) (w k) B ∧ |(β k).1 x| ≤ B ∧ Around A x fun p y => u k p = D p * (β k).1 y) ∧
    A.Sums x (m + 1) (fun i => π.c i • (0, (times x (h x i) (θ x i)).2)) (∑ k, (0, (times x (β k) (w k)).2) - (0, (η x).2))

variable (F) in
structure Tidy (π : Patches P) (a : ℕ → ℝ) : Prop where
  div : W ∈ Y.Div
  depth : W ≤ τ
  nonneg : 0 ≤ D
  le : D ≤ W ⊔ 0
  tame : D ∈ F.Tame
  base (k) : u k ∈ F.Tame
  weight (i p) : |π.w i p| ≤ 1
  tube (i) : 0 ≤ π.e i ∧ π.G i ≤ π.e i
  one_le (i) : 1 ≤ π.r i
  r_le (i) : π.r i ≤ a i
  dom (i) : F.Dom (π.r i) (π.w i * (D ⊓ π.e i))
  bounded (i) : Bounded F (π.Θ i) (a i)
  summable : Summable fun i => |π.c i| * (π.r i * a i)

variable {A m τ W D u} {π : Patches P} {a : ℕ → ℝ} {U : Ultrafilter P} {l i : ℕ} {ε : ℝ}

theorem cls_zero {L} {v : P → ℝ} (e : v =ᶠ[L] 0) (h : v ∈ F.Tame) : F.cls L (X v) = 0 := (flat_zero e).cls h

theorem based_of_norm {ζ a b} (p : 0 ≤ a) (h : ‖F.cls (F.near F.z U) ζ‖ ≤ b) : Based F U u ζ a b := ⟨0, fun _ => ⟨zero_mem _, by simpa⟩, by simpa⟩

namespace Tidy
variable (t : Tidy F τ W D u π a)
include t
omit [Fintype κ]

theorem pos (i) : 0 < π.r i := one_pos.trans_le (t.one_le i)
theorem tame_patch (i) : π.w i * (D ⊓ π.e i) ∈ F.Tame := ⟨_, (t.pos i).le, t.dom i⟩
theorem trim_nonneg (l) : 0 ≤ trim F.z W D l := le_inf t.nonneg le_sup_right
theorem bounded_cycle (i) : Bounded F (π.cycle D i) (π.r i * (F.R * fee F) * a i) := (bounded_X (t.dom i) (t.pos i)).mul (t.bounded i)

theorem trim_eq (h : ∀ᶠ p in U, W p ≤ (l + 1) * F.z p) : trim F.z W D l =ᶠ[F.near F.z U] D :=
  ⟨(l + 2 : ℝ) • F.z - W, by have := t.div; have := F.dom.div; divisor, h.mono fun p h => by dsimp; linarith,
    fun p _ _ q => min_eq_left ((t.le p).trans (max_le_max_right _ (by dsimp at q ⊢; linarith)))⟩

end Tidy

end
end FormsAsCovers.Near.Arch
