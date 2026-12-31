import GaussianModel.SteinbergForms.FilledFibre.Forms.Operators

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Divisor (Ample)
open Maass.Reduction.ValuationRanks.Valuations (diag)
open FilledFibreForms

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K]

namespace Frames.Vertex
variable {Y : Frames n K} (v w : Y.Vertex) {D E F : Divisor n} {a b : Y.Pt → Bop K} {s t θ : ℝ}

theorem vanishes_of_length (h : a ∈ Y.forms D) (l : ∀ᶠ y in v.mean.ae, (a y).lattice ≤ ball s) (z : v.length s (t - v.height D) a ≤ 0) : v.Vanishes D t a :=
  ⟨h, v.maximum h fun _ => (v.mean.mono_ae (l.mono fun _ l => len_mono_left (inf_le_of_left_le (le_inf le_rfl l)) _) (bdd_lenIn ..) (bdd_lenIn ..)).trans z⟩

theorem length_eq_zero (l : ∀ᶠ y in v.mean.ae, (a y).lattice ≤ ball t) (s) : v.length s t a = 0 :=
  (v.mean.congr_ae (g := fun _ => 0) (l.mono fun _ l => len_of_le (inf_le_of_left_le l))).trans (by simp)

theorem vanishes_iff_ae (h : a ∈ Y.forms D) : v.Vanishes D t a ↔ ∀ᶠ y in v.mean.ae, (a y).lattice ≤ ball (t - v.height D) :=
  ⟨(·.ae), fun l => v.vanishes_of_length h l (v.length_eq_zero l _).le⟩
theorem vanishes_iff_length (h : a ∈ Y.forms D) : v.Vanishes D t a ↔ ∀ s, v.length s (t - v.height D) a = 0 :=
  ⟨fun k => v.length_eq_zero k.ae, fun z => let ⟨s, l⟩ := v.exists_ae_le h; v.vanishes_of_length h l (z s).le⟩
theorem vanishes_iff_value (h : a ∈ Y.forms D) (o : Off Y.sites a) : v.Vanishes D t a ↔ (v.value a).lattice ≤ ball (t - v.height D) := by
  simp only [v.vanishes_iff_length h, le_ball_iff_len (Bop.lattice_within _), ← v.lenIn_value _ _ h o, lenIn]

variable {v} in
theorem _root_.SteinbergForms.Filling.Frames.List.Vanishes.change (h : v.Vanishes D t a) (m : a ∈ Y.forms E) (l : s - v.height E ≤ t - v.height D) : v.Vanishes E s a :=
  (v.vanishes_iff_ae m).2 (h.ae.mono fun _ h => h.trans (ball_le_ball l))
@[simp] theorem value_zero : v.value 0 = 0 := v.value_const .zero
@[simp] theorem value_one : v.value 1 = 1 := v.value_const .one
@[simp] theorem span_lattice (D) : span (v.lattice D) = Y.frame D := by simp [List.lattice]
theorem twist_lattice (t D) : twist t (v.lattice D) = sub (Y.frame D) ⊓ (v.jet D D).submodulePreimage (ball (t - v.height D)) := by
  rw [List.lattice, Hom.map_inf, twist_sub, ← preact_twist, twist_ball, sub_eq_add_neg]

theorem jet_one (l : D ≤ E) (F) : (v.jet E F).comp (Y.act D E 1) = v.jet D F := by simp [v.jet_act F (Acts.one l).1 .one]
theorem image_jet (D F) : (v.jet D F).image (Y.frame D) = (v.jet D F).range := by rw [← Lin.Map.image_comp, v.jet_one le_rfl]
theorem act_jet (h : Y.Acts D E a) (F M) : (v.jet E F).act ((Y.act D E a).act M) = (v.onJets F a).act ((v.jet D F).act M) := by
  rw [← act_comp, v.jet_act F h.1 h.2, act_comp]

theorem frame_inf_ker (D) : Y.frame D ⊓ (v.jet D D).ker = ⊥ := by
  have : sub (Y.frame D ⊓ (v.jet D D).ker) ≤ v.lattice D := by rw [Hom.map_inf, ← preact_sub, List.lattice]; gcongr; simp
  exact sub_le_ball_iff.1 (sub_within_iff.1 (this.trans_within (v.bounded D)))
theorem rk_jet {X} (l : X ≤ Y.frame D) : rk ((v.jet D D).image X) = rk X := by
  simpa [le_bot_iff.1 ((inf_le_inf_right _ l).trans (v.frame_inf_ker D).le)] using (v.jet D D).rk_exact X
@[simp] theorem rk_jets (D) : rk (v.jets D) = rk (Y.frame D) := by rw [← v.rk_jet le_rfl, image_jet]

theorem preact_one (h : D ≤ E) : sub (Y.frame D) ⊓ (Y.act D E 1).submodulePreimage (v.lattice E) = twist (v.height D - v.height E) (v.lattice D) := by
  rw [← v.into (Divisor.deg_le h), Hom.map_inf, twist_sub, ← preact_twist, twist_ball, sub_add_eq_add_sub, add_neg_cancel, zero_sub]
  congr 1
  refine eq_of_forall_le_iff fun M => ?_
  rw [← act_le_iff, List.lattice, le_inf_iff, ← act_le_iff, ← act_comp, v.jet_one h, act_le_iff (a := v.jet D E), and_iff_right ((Acts.one h).act_le_sub M)]

theorem jet_le (D F) : (v.jet D F).act (v.lattice D) ≤ twist (-v.height D) (lat (v.jets F)) := by
  have l : D ≤ D ⊔ F := le_sup_left
  have := act_mono (v.jet _ F) (act_le_iff.2 ((v.preact_one l).ge.trans inf_le_right))
  rw [← act_comp, v.jet_one l, v.onto (Divisor.deg_le le_sup_right), act_twist, twist_le_iff, twist_twist] at this
  exact this.trans (twist_le_twist (by linarith) le_rfl)

variable {M : K.Mod (Fin (Y.dim E))}
theorem le_twist_iff (l : M ≤ sub (Y.frame E)) : M ≤ twist t (v.lattice E) ↔ (v.jet E E).act M ≤ ball (t - v.height E) := by
  rw [twist_lattice, le_inf_iff, act_le_iff, and_iff_right l]
theorem act_le (h : v.Vanishes (E - D) t a) (o : Off Y.sites a) : (Y.act D E a).act (v.lattice D) ≤ twist t (v.lattice E) := by
  have k : Y.Acts D E a := ⟨h.1, o⟩
  grw [v.le_twist_iff (k.act_le_sub _), v.act_jet k, jet_le, twist_lat, diag_le_ball ((v.vanishes_iff_value h.1 o).1 h) inf_le_right]
  exact ball_le_ball (by rw [_root_.map_sub]; linarith)
end Frames.Vertex

end SteinbergForms.Filling
