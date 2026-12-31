import GaussianModel.Ramanujan.FormalSchemes.Completion.Chart
import GaussianModel.Ramanujan.FormalSchemes.Completion.RegularFunctions
import GaussianModel.Ramanujan.FormalSchemes.ProjectiveModel.Defs
import GaussianModel.Ramanujan.Variety.Smooth.RegularAlong
import GaussianModel.Ramanujan.Variety.Dimension.GeneralPosition

noncomputable section

namespace RamanujanBound.Formal.Example

open TopologicalSpace Filter Variety

variable {k : Type} [Field k] [IsAlgClosed k] {X : Variety k} [X.Projective]

section
variable {I : Ideal X.A} [X.Homog I] {w : X.G ≃+ ℤ} {s : X.Form} {V : Opens (Pt I)} {f : Sec (opens I s)} (c : s.IsChart) (hf : f ∈ piece w _ 0)
include c hf

theorem exists_basic (N : ℕ) : ∃ (m : ℕ) (a : X.Form), a.deg = m • s.deg ∧ toSec _ s.val ^ m * f - toSec _ a.val ∈ fil _ N ∧
    ∀ x, x ∈ opens I (s * a) ↔ ∃ h : x ∈ opens I s, ev h f ≠ 0 := by
  obtain ⟨m, a, ha, e⟩ := exists_fraction (Ideal.le_radical c.mem_irr) le_rfl hf (N + 1)
  refine ⟨m, ⟨_, a, ha⟩, by simp, fil_anti N.le_succ e, fun x => ?_⟩
  rw [opens_mul, Opens.mem_inf, ← exists_prop]
  refine exists_congr fun h => value_ne_zero.symm.trans ?_
  rw [← ev_toSec h, ← ev_of_fil h e]
  simp [value_ne_zero.2 h]

theorem basic_fraction (l : V ≤ opens I s) (b : ∀ x, x ∈ V ↔ ∃ h : x ∈ opens I s, ev h f ≠ 0) {g : Sec V} (hg : g ∈ piece w V 0) (N : ℕ) :
    ∃ m : ℕ, ∃ a ∈ piece w _ 0, res l f ^ m * g - res l a ∈ I.map (toSec V) ^ N := by
  obtain ⟨m, a, d, e, b'⟩ := exists_basic c hf N
  obtain rfl : V = opens I (s * a) := SetLike.ext fun x => (b x).trans (b' x).symm
  obtain ⟨j, u, hu, z⟩ := exists_fraction (Ideal.le_radical (c.mul a).mem_irr) le_rfl hg N
  replace hu : u ∈ X.deg (((m + 1) * j) • s.deg) := by convert hu using 2; simp [d]; module
  let q := chart I s w (s.frac ((m + 1) * j) u)
  refine ⟨j, q, q.2, mem_pow_of_fil (c.mul a) (sub_mem (by simpa using SetLike.mul_mem_graded (SetLike.pow_mem_graded j (res_mem w l hf)) hg)
    (res_mem w l q.2)) ((Ideal.unit_mul_mem_iff_mem _ ((isUnit_toSec w l).pow ((m + 1) * j))).1 ?_)⟩
  have e := res_mem_fil l e
  have hq := congrArg (Ideal.Quotient.mk (fil _ N) ∘ res l) (chart_frac w hu)
  simp only [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_pow, res_toSec, sub_eq_zero, Form.val_mul, Function.comp] at e z hq ⊢
  rw [← e] at z
  linear_combination z - hq

theorem basic_kernel (l : V ≤ opens I s) (b : ∀ x, x ∈ V ↔ ∃ h : x ∈ opens I s, ev h f ≠ 0) {g} (hg : g ∈ piece w _ 0) {N : ℕ}
    (h : res l g ∈ I.map (toSec V) ^ N) : ∃ m : ℕ, f ^ m * g ∈ I.map (toSec _) ^ N := by
  obtain ⟨m, a, -, e, b'⟩ := exists_basic c hf N
  obtain rfl : V = opens I (s * a) := SetLike.ext fun x => (b x).trans (b' x).symm
  obtain ⟨i, u, -, z⟩ := exists_fraction (Ideal.le_radical c.mem_irr) le_rfl hg N
  obtain ⟨j, h⟩ := exists_pow_mul_mem (I := I) (a := u) (N := N) (Ideal.le_radical (c.mul a).mem_irr)
    (by simpa using sub_mem (Ideal.mul_mem_left _ (toSec _ s.val ^ i) (pow_le_fil h)) (res_mem_fil l z))
  refine ⟨j, mem_pow_of_fil c (SetLike.mul_mem_graded (SetLike.pow_mem_graded j hf) hg)
    ((Ideal.unit_mul_mem_iff_mem _ ((isUnit_toSec w (le_refl (opens I s))).pow ((m + 1) * j + i))).1 ?_)⟩
  have h := toSec_mem_fil (U := opens I s) h
  simp only [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_pow, sub_eq_zero, Form.val_mul] at e z h ⊢
  rw [← e, ← z] at h
  linear_combination h

end

variable (X) in
structure Data where
  w : X.G ≃+ ℤ
  polarises : X.Polarises (w.symm 1)
  (r c : ℕ)
  two_le : 2 ≤ r
  t : Fin c → X.Form
  pos (j : Fin c) : 0 < w (t j).deg
  I : Ideal X.A
  [homog : X.Homog I]
  span : I = .span (.range fun j => (t j).val)
  dim_eq : X.dim = r + c
  dim_le : ∀ x ∈ X.zeros I, x.dim ≤ r
  smooth : X.SmoothAlong I
  weakLef : X.WeakLefschetz₃ I

attribute [instance] Data.homog

namespace Data

variable (D : Data X) (p : ℕ)

def IsChart (U : Opens (Pt D.I)) : Prop := ∃ s : X.Form, U = opens D.I s ∧ s.IsChart ∧ ∃ B : X.PBasis p X.dim, B.s.val ∣ s.val

variable [Fact p.Prime] [CharP k p] [X.Integral]

end Data

end RamanujanBound.Formal.Example
