import GaussianModel.Foundations.Laurent.Dirichlet.SheetValuations
import GaussianModel.Foundations.Laurent.TwoVariables.Composition
import GaussianModel.Foundations.Laurent.TwoVariables.LatticeExtension
import GaussianModel.Foundations.Laurent.GaloisGroup.Main
import GaussianModel.Foundations.Laurent.Clifford.Defs

noncomputable section
namespace GaussianFoundations.Laurent.Dirichlet
open Set Function Filter Topology Label Ser

variable {F F' F'' : Type} [OpField F] [OpField F'] [OpField F''] {φ : F →ₒ F'} {γ : Type*} [MulAction Sym γ] {z : γ}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G]

@[ext] structure Point (φ : F →ₒ F') where
  c : Scalar F'
  n : ℕ
  c_ne : c ≠ 0 := by simp
  pos : 0 < n := by positivity

namespace Point
variable (p : Point φ)
attribute [simp] c_ne pos

def val : Scalar (Ser F') := C.scalar p.c * t F' ^ p.n

@[simp] theorem n_ne : p.n ≠ 0 := p.pos.ne'
theorem one_le : (1 : ℝ) ≤ p.n := mod_cast p.pos
@[simp] theorem val_ne : p.val ≠ 0 := by simp [val]
@[simp] theorem ord_val : ord p.val = p.n := by simp [val]

def emb : Ser F →ₒ Ser F' := (subst p.val).comp (Ser.map φ)

theorem scales : Scales p.emb p.n := by simpa [emb] using (scales_subst (s := p.val) (by simp)).comp (scales_map φ)
instance : Adic p.emb := p.scales.adic
@[simp] theorem emb_C (x) : p.emb (C x) = C (φ x) := by simp [emb]
@[simp] theorem emb_t : p.emb.scalar (t F) = p.val := by simp [emb]

end Point

def ev (p q : Point φ) : PartialHom (Ser (Ser F)) (Ser F') := Ser.eval φ (p.val / q.val) q.val

section
variable {p q : Point φ} {X X' : Ser (Ser F)} {Z : Ser F} {e r : ℝ}

@[simp] theorem ord_ratio : ord (p.val / q.val) = p.n - q.n := by simp [div_eq_mul_inv, sub_eq_add_neg]
theorem ev_series (h : X ∈ plane F) : ev p q X ∈ series F' := eval_mem_series h

variable (l : q.n < p.n)
include l

theorem ev_mul (h : X ∈ plane F) (k : X' ∈ plane F) : ev p q (X * X') = ev p q X * ev p q X' := eval_mul (by simpa) (by simp) h k
end

variable (F G) in
structure Disc where
  Y : Cover (Ser F) G
  D : ℝ
  one_le : 1 ≤ D
  poles : Y.Poles D
  centre : Subgroup.center G = ⊥
  connected {F' : Type} [OpField F'] {φ : F →ₒ F'} (p : Point φ) : (Y.image p.emb).Connected
  edge : Link (Ser (Ser F)) G
  isIso_edge : (Y.image mulVar).IsIso (Y.image (Ser.map C)) edge

namespace Disc
variable (𝒟 : Disc F G) (p q r : Point φ)

def fibre : Cover (Ser F') G := 𝒟.Y.image p.emb

def c : Link (Ser F') G := Classical.epsilon ((𝒟.fibre p).IsIso (𝒟.fibre q))

class HasEquivalentFibres : Prop where
  out {F' : Type} [OpField F'] {φ : F →ₒ F'} (p q : Point φ) : 𝒟.fibre p ≋ 𝒟.fibre q

structure IsOuter (f : G → ℝ) (a b : Frame) (Θ : Side → Ser (Ser F)) : Prop where
  continuous : Continuous f
  frames : a ⫫ b
  outer : Outer (Θ .left) (Θ .right)
  above (s) : Above s (𝒟.edge a b) (Θ s) (s.sign * f ·) (3 * 𝒟.D)

def Solved (j : Irrep G → ℂ) (K : ℝ) : Prop :=
  ∀ {F' : Type} [OpField F'] {φ : F →ₒ F'} {p q : Point φ} (ρ : Irrep G) (M) {a b Θ}, q.n < p.n →
    𝒟.IsOuter (fun g => (M * ρ.hom g).trace.re) a b Θ → ∀ s, Above s (𝒟.c p q a b) (ev p q (Θ s))
      (fun g => s.sign * (M * ρ.H j (p.n, 1) (q.n, g)).trace.re) (K * p.n)

theorem poles_fibre : (𝒟.fibre p).Poles (p.n * 𝒟.D) := 𝒟.poles.image p.scales
theorem connected_fibre : (𝒟.fibre p).Connected := 𝒟.connected p

theorem poles_edge : 𝒟.edge.Poles (2 * 𝒟.D) :=
  (𝒟.isIso_edge.poles (𝒟.poles.image scales_mulVar) (𝒟.poles.map C)).mono (by linarith)

variable {𝒟 p q} in
theorem c_eq {m} (i : (𝒟.fibre p).IsIso (𝒟.fibre q) m) : 𝒟.c p q = m :=
  (𝒟.connected p).isIso_unique 𝒟.centre (Classical.epsilon_spec ⟨m, i⟩) i

variable [𝒟.HasEquivalentFibres]

theorem isIso : (𝒟.fibre p).IsIso (𝒟.fibre q) (𝒟.c p q) := Classical.epsilon_spec (HasEquivalentFibres.out p q)
theorem comp : (𝒟.c p q).Comp (𝒟.c q r) (𝒟.c p r) := c_eq ((𝒟.isIso p q).mul (𝒟.isIso q r)) ▸ (𝒟.isIso p q).comp (𝒟.isIso q r)
theorem poles_c : (𝒟.c p q).Poles (p.n * 𝒟.D + q.n * 𝒟.D) := (𝒟.isIso p q).poles (𝒟.poles_fibre p) (𝒟.poles_fibre q)

theorem c_ne_zero {a b} (ab : a ⫫ b) {B} (o : IsOpen B) (n : B.Nonempty) : 𝒟.c p q a b B ≠ 0 := by
  rw [Ne, eq_zero_iff _ o.measurableSet, (𝒟.connected_fibre p).isHaar.law_isIso (𝒟.isIso p q) ab]; exact o.measure_ne_zero _ n

end Disc
end GaussianFoundations.Laurent.Dirichlet
