import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.ThickSheafBound

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Hecke
open CategoryTheory RamanujanBound RamanujanBound.Axes Filter Topology Set Transport Grand.GradedComplexes
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Tests.Space (polar)
variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {Y : X.Over} {t : ℕ → Test H} {h B G G' W : Deg H} {ω : ℝ → ℝ} {r b x : ℝ}
  {E : Y.Cx H} {N : ℕ}

abbrev Killed (G : Deg H) (E : Y.Cx H) : Prop := Kills ((Y.all.cox H).form G) (𝟙 E.obj)

theorem killed_iff (p : 0 ≤ G.1) : Killed G E ↔ Shear.sec (Y.all.cen G 1) G E = 0 := by
  rw [Killed, kills_id, show ((Y.all.cox H).form G).cen = Y.all.cen G 1 from Subtype.ext (ite_eq_left p)]
  exact ⟨fun e => ObjectProperty.hom_ext _ e, congrArg InducedCategory.Hom.hom⟩

theorem Killed.mono (k : Killed G E) (p : 0 ≤ G.1) (l : G.1 ≤ G'.1) : Killed G' E := k.of_dvd ⟨_, ((Y.all.cox H).form_sub p l).symm⟩

theorem exists_supportFrameCostConst (d : ℕ) [NeZero d] : ∃ c, HasFrames d 2 c ∧ ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {H : (convex P).Convex} {Y : X.Over} {h G : Deg H}
    {E : Y.Cx H}, IsAmple (Y.all.rich H) h → 0 ≤ G.1 → Dom (Y.all.rich H) (c⁻¹ • h) G → IsFine {G.1} h E → Killed G E := by
  obtain ⟨C, z, one, -, all⟩ := Frame.exists_sharp d
  obtain ⟨c, f, l⟩ := ((Frame.exists_rounds d 2).and (tendsto_inv_atTop_zero.eventually_le_const (Frame.tiny_spec (d := d) one).1)).exists
  exact ⟨c, f, fun {P _ X H Y h G E} am p dom fine => (killed_iff p).2 <|
    (all ⟨Y.all.rich H, ⟨Y.Cᵐᵒᵖ⟩⟩ h am).choose_spec.kills (D := {G.1}) (by rintro _ rfl; exact ⟨p, G, rfl, dom.of_le am.nef l⟩) fine rfl⟩

variable (d) in
irreducible_def supportFrameCostConst : ℝ := (exists_supportFrameCostConst d).choose

theorem frames : HasFrames d 2 (supportFrameCostConst d) := by rw [supportFrameCostConst]; exact (exists_supportFrameCostConst d).choose_spec.1

variable (d) in
theorem one_le_supportFrameCostConst : 1 ≤ supportFrameCostConst d := frames.1

variable (X) in
abbrev Small (h G : Deg H) : Prop := IsSmall h (supportFrameCostConst d) (X.self.all.rich H) G

theorem Small.dom (s : Small X h G) (n : IsConvex h.1) : Dom (X.self.all.rich H) ((supportFrameCostConst d)⁻¹ • h) G :=
  have := one_le_supportFrameCostConst d; Dom.of_le n s (by gcongr; linarith)

theorem Small.killed (s : Small X h G) (am : IsAmple (X.self.all.rich H) h) (p : 0 ≤ G.1) (f : IsFine {G.1} h E) : Killed G E :=
  (exists_supportFrameCostConst d).choose_spec.2 am p (supportFrameCostConst_def d ▸ s.dom am.nef) f

theorem fine_empty {D} (f : IsFine D h E) : IsFine ∅ h E := ⟨f.1, f.2, f.3.1, nofun⟩

variable (H) in
abbrev nefs : PointedCone ℝ (Deg H) := (convex P).Convex.comap (Deg H).subtype

structure Above (B : Deg H) (r : ℝ) (N : ℕ) (h : Deg H) : Prop where
  out : h - r • (polar H + N • B) ∈ nefs H

theorem Above.mono (a : Above B r N h) (n : B ∈ nefs H) (l : x ≤ r) : Above B x N h :=
  ⟨by convert add_mem a.1 ((nefs H).smul_mem (sub_nonneg.2 l) ((nefs H).add_mem (x := polar H) H.2 (nsmul_mem n N))) using 1; module⟩

theorem Above.of_le {n : ℕ} (a : Above B r N h) (nef : B ∈ nefs H) (p : 0 < r) (l : n ≤ N) : Above B r n h :=
  ⟨by convert add_mem a.1 ((nefs H).smul_mem (mul_nonneg p.le (sub_nonneg.2 (Nat.cast_le.2 l))) nef) using 1; module⟩

theorem Above.polar (a : Above B r N h) (n : B ∈ nefs H) (p : 0 < r) : h - r • polar H ∈ nefs H := by
  convert add_mem a.1 ((nefs H).smul_mem p.le (nsmul_mem n N)) using 1; module

theorem Above.ample (a : Above B r N h) (n : B ∈ nefs H) (p : 0 < r) : IsAmple (Y.all.rich H) h := ⟨r, p, a.polar n p⟩

theorem Above.dom (a : Above B r N h) (p : 0 < r) (q : 0 ≤ x) (k : Dom (Y.all.rich H) (x • B) G) : Dom (Y.all.rich H) ((x / r) • h) (N • G) :=
  ((k.smul N.cast_nonneg).add (.zero ((nefs H).add_mem ((nefs H).smul_mem (div_nonneg q p.le) a.1) ((nefs H).smul_mem (x := Tests.Space.polar H) q H.2)))).congr
    (by match_scalars <;> field)

variable (X B r) in
def Always (Φ : ℕ → Deg H → ∀ ⦃Y : X.Over⦄, Stability (Y.Cx H) → Y.Cx H → ℝ → Prop) : Prop :=
  ∀ ⦃ω : ℝ → ℝ⦄, Tendsto ω (𝓝[>] 0) (𝓝 0) → ∀ ε > 0, ∀ᶠ N in atTop, ∀ ⦃h⦄, Above B r N h → ∀ ⦃Y : X.Over⦄ ⦃σ⦄ ⦃E : Y.Cx H⦄ ⦃m⦄, Rounds h 2 (supportFrameCostConst d) σ →
    IsFine ∅ h E → HasModulus h ω m E → Φ N h σ E (ε * m)

variable (nef : B ∈ nefs H) (pG : 0 ≤ G.1)
include nef pG

omit pG in
theorem Above.small (a : Above B r N h) (p : 0 < x) (k : Dom (X.self.all.rich H) (x • B) G) (l : x * (20 * supportFrameCostConst d) ≤ r) : Small X h (N • G) := by
  have := one_le_supportFrameCostConst d
  have r0 : 0 < r := lt_of_lt_of_le (by positivity) l
  exact (a.dom r0 p.le k).of_le (a.ample nef r0).nef (by grw [← l, div_mul_cancel_left₀ p.ne'])

omit nef pG in
theorem loss_form (p : 0 ≤ W.1) : loss h ((Y.all.cox H).form W).g ((Y.all.cox H).form W).x E = along h W E := congrArg (loss h W · E) (ite_eq_left p)

end FormsAsCovers.Summit.Hecke
