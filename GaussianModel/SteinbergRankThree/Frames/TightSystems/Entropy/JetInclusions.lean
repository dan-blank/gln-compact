import GaussianModel.SteinbergRankThree.Frames.TightSystems.Defs

noncomputable section

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {T : Frame Ω G P} {E E' α β ψ : Profile G} {N A B N' A' B' C Q : Ω.Sub Unit} {X Y Z X' Y' Z' : Sys Ω} {ε δ w σ τ : ℝ}
  {f : Ω.Map Unit Unit} {u : Label Ω ℝ} {g : ℝ → ℝ}

variable (v) in
def JetsInto (E : Profile G) (ε : ℝ) (X Y : Sys Ω) : Prop := ∀ ⦃X' Y'⦄, v.IsJetSys E X X' → v.IsJetSys E Y Y' → ∀ δ > ε, Into v.const δ X' Y'

namespace JetsInto

theorem mono (h : v.JetsInto E ε X Y) (l : ε ≤ δ) : v.JetsInto E δ X Y := fun _ _ x y η k => h x y η (l.trans_lt k)

variable (e : S.IsCell E)
include e

theorem refl (x : X.Over v.const v.field) : v.JetsInto E 0 X X := by
  rintro _ _ ⟨N, A, B, s, j, rfl⟩ ⟨N', A', B', rfl, j', rfl⟩ δ p
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 s
  have ⟨n, a, _⟩ := Sys.over_sys.1 (s ▸ x)
  have ⟨n', a', _⟩ := Sys.over_sys.1 x
  rw [← sys_perm g]
  exact IsJets.into (by simpa using j.perm e (v.field.inf (v.const_le n) a) g) e (v.field.inf (v.const_le n') a') j' n' inf_le_left p

theorem trans (h : v.JetsInto E ε X Y) (h' : v.JetsInto E δ Y Z) (y : Y.Over v.const v.field) : v.JetsInto E (ε + δ) X Z := fun _ _ x z η l =>
  have ⟨B, b⟩ := v.exists_isJets e (v.field.inf (v.const_le y.1) y.2)
  have j : v.IsJetSys E Y _ := ⟨_, _, B, Y.sys_source, b, rfl⟩
  ((h x j ((η + ε - δ) / 2) (by linarith)).trans (h' j z ((η + δ - ε) / 2) (by linarith))).mono (by linarith)

theorem excess_image_stack_le (a : v.field A) (a' : v.field A') (c : v.const f.graph) (w : u.IsUniform) (o : u.Off A) (o' : u.Off A')
    (k : u.Off f.graph) : exc (f.image (v.stack E u A)) (v.stack E u A') ≤ exc (f.image A) A' :=
  have b : v.field (f.image A) := Class.HasMap.image (v.const_le c) a
  have i : u.Off (f.image A) := Class.HasMap.image k o
  (excess_mono₃ (((Label.hasIntegral_const k).relImage (v.hasIntegral_stack e a o)).le (v.hasIntegral_stack e b i) (v.image_shade_le e a c)) le_rfl).trans
    (v.excess_stack_le e b a' w i o')

end JetsInto

end SteinbergRankThree.Surface.Var
