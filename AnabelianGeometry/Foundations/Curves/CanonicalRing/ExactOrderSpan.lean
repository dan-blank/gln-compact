import Mathlib
import AnabelianGeometry.Foundations.Curves.CanonicalRing.SimplePoleConstant

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem isDivOf_mul_add₃ {f g : C.F} {Df Dg : C.Dv} (hf : B.IsDivOf Ω C.F f Df)
    (hg : B.IsDivOf Ω C.F g Dg) : B.IsDivOf Ω C.F (f * g) (Df + Dg) := by
  intro V t ht
  rw [map_mul, hf V t ht, hg V t ht, Finsupp.add_apply, zpow_add₀ (B.Voc_unif_ne_zero V ht)]

theorem isDivOf_pow₇ {f : C.F} {Df : C.Dv} (hf : B.IsDivOf Ω C.F f Df) (n : ℕ) :
    B.IsDivOf Ω C.F (f ^ n) (n • Df) := by
  induction n with
  | zero => intro V t ht; simp
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact isDivOf_mul_add₃ ih hf

end PadicSections.G.Mv
