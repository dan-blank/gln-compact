import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.InductiveStep.PlateauHypotheses
import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.NearlyRegularApproximation

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Whole.SquareSetting

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Far.Halves Set Covers
open Grand.Variety (late emb)
open scoped Grand.Volume NNReal

variable {P : Type} [Divisors P] {d n : ℕ} {X : Summit.Model P d} {L : Lin} [World L] [Arith L] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Polytopes.Ready L n}
  [NeZero d] {N : ℕ} {D : Data X c} {H : (convex P).Convex}

variable (D N) in
structure Heights (b : Numbers) where
  𝓑 : Finset (ℝ × ℝ)
  pos : 0 < N
  mem : ∀ t ∈ Finset.Icc 1 N, ((t : ℝ), (t : ℝ)) ∈ 𝓑
  range : ∀ t ∈ 𝓑, t.1 ∈ Icc 0 b.K ∧ t.2 ∈ Icc 0 b.K
  allows : D.other ≠ 0 ∨ ∀ t ∈ 𝓑, t.1 = t.2

structure Covering (p : PolarisationChoice D H) (S : Scales) (b : Numbers) (T : ℚ) (k : ℕ) where
  eqT : T = b.T
  half : b.T ≤ 1 / 3
  two : 2 ≤ b.K
  Y : Level → X.Over
  z : Fin k → Level → Deg H
  small (i q) : 0 ≤ (z i q).1 ∧ In b.T (S.N q • p.Z) (z i q)
  M (q : Level) : Bool → (Y q).Mod H
  R (q : Level) (a : Deg H) : Submodule (Y q).Cᵐᵒᵖ ((total (M q)).obj a)
  covers (q : Level) : Presented ((p.geometry S half two).degrees q) b (b.step d) (range (z · q |>.1)) (R q) (Y q).flat.flat

namespace Covering

variable {p : PolarisationChoice D H} {S : Scales} {b : Numbers} {T : ℚ} {k : ℕ} (W : Covering p S b T k) (B : Heights N D b) (U : Set (X.self.all.Alg H))
  (Z : Level → Set (RamanujanBound.Axes.Form (X.self.all.deg H)))

abbrev setting := (p.geometry S W.half W.two).setting (fun _ => X.self.C) U Z B.pos B.allows B.mem (s := 3 * b.T) (𝓣 := ∅) (ε := 0) (J := .refl _) W.covers W.eqT
  (by linarith only [W.half]) (one_le_two.trans W.two) (z := W.z)
  (fun i q => ⟨⟨i, rfl⟩, (W.small i q).1, by
    have more := ((p.cR.smul (x := 2 * b.K) (by linarith only [W.two])).add ((p.cZ.smul (zero_le_two.trans (S.two q))).smul (x := 2 * b.K - 1) (by linarith only [W.two]))).smul b.mem.1.le
    exact ⟨((W.small i q).2.1.add more).congr, ((W.small i q).2.2.add more).congr⟩⟩)
  (fun t m => by
    obtain ⟨⟨x, y⟩, two⟩ := And.intro (B.range t m) W.two
    have lo := le_min x.1 y.1; have hi := max_le x.2 y.2
    exact ⟨le_add_of_nonneg_left (by positivity), by linarith only [div_le_one_of_le₀ (b := 2 * b.K) (hi.trans (by linarith only [two])) (by positivity), two, W.half],
      by linarith only [lo, hi]⟩) nofun (fun s _ => ⟨s, rfl⟩) fun _ => by rw [Finset.coe_empty, image_empty]; exact alike_empty ..

theorem isRun : letI := D.hosts.consts; IsRun p (W.setting B U Z) S.N :=
  letI := D.hosts.consts
  ⟨⟨rfl, rfl⟩, rfl, fun _ => rfl, fun _ => rfl, S.top, rfl, rfl, fun ⟨_, m⟩ => by
    obtain ⟨t, -, rfl⟩ := (@Finset.mem_image _ _ (_) _ _ _).1 m
    obtain ⟨⟨lo, hi⟩, two⟩ := And.intro (Finset.mem_Icc.1 t.2) W.two
    change min (t.1 : ℝ) t.1 / (2 * b.K) + 3 * b.T - 3 * b.T ∈ _
    rw [add_sub_cancel_right, min_self, ← one_div]
    exact ⟨by gcongr; exact mod_cast lo, (div_le_self (by positivity) (by linarith only [two])).trans (mod_cast hi)⟩⟩

end Covering

def Data.slowFactor (D : Data X c) (slack : ℝ) : Factor D.slow :=
  ⟨(D.π <| c.Θ.Q D.χ ·), {W | IsConvex W ∧ 0 ≤ W}, {Z ∈ D.bases | D.footed.IsInner Z}, D.small.map D.turn, ∅, ∅, slack⟩

def Data.IsFinite (D : Data X c) {I : Type} (S : Robustness.Scale I H) (Z : Deg H) : Prop := ∀ ⦃u : Deg H⦄ ⦃ν : I → ℝ⦄ ⦃x : ℝ⦄, Summit.Transport.IsAmple (X.self.all.rich H) u → Diagonal.IsLarge u.1 →
  0 < x → (∀ᶠ i in S.l, x * S.N i ≤ ν i) → Diagonal.NearlyFinite D.slow ((𝓝 1 ⊓ 𝓟 (D.footed.labels univ)).map D.turns) S.l (u + ν · • Z) S.t

end FormsAsCovers.Summit.Robustness.Whole.SquareSetting
