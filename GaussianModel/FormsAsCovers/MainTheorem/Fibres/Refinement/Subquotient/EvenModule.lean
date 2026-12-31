import GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.LegsAtInfinity
import GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.ConstantSlopes

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand.Variety Grand.GradedComplexes Filter Topology Products Products.Rough Prime.Yoneda Finset
open Grand.Limit (Divisors IsConvex)
open Free (act)
open Model.Over (Flat)

theorem HasSlope.real {f r} {ε : ℝ} (h : HasSlope f r) (k : Bends f (0, 1, 0)) (mono : Rises f) (R : ℕ) (pos : 0 < ε) : ∀ᶠ s : ℝ in atTop, ∀ w ∈ Set.Icc 0 (R * s), ∀ a ≥ (0 : ℝ), ∀ b ≥ (0 : ℝ),
    ∀ᶠ p : ℝ in atTop, |f (w, p + a, s + b) - f (w, p, s) - b * (r * p)| ≤ (ε * (b + 2) + |r|) * p := by
  filter_upwards [h.many R pos, eventually_ge_atTop 0] with s l s0 w m a a0 b b0
  filter_upwards [l w m ⌊b⌋₊, l w m ⌈b⌉₊, eventually_ge_atTop 0, (tendsto_id.const_mul_atTop pos).eventually_ge_atTop ((⌈a⌉₊ + 1) * (f (w, 1, s + ⌈b⌉₊) - f (w, 0, s + ⌈b⌉₊)))]
    with p x y p0 (big : _ ≤ ε * p)
  have h₁ := @mono (w, p, s + ⌊b⌋₊) (w, p + a, s + b) ⟨m.1, p0, by dsimp; positivity⟩ ⟨le_rfl, by simpa, by simpa using Nat.floor_le b0⟩ rfl
  have h₂ := @mono (w, p + a, s + b) (w, p + a, s + ⌈b⌉₊) ⟨m.1, add_nonneg p0 a0, add_nonneg s0 b0⟩ ⟨le_rfl, le_rfl, by simpa using Nat.le_ceil b⟩ rfl
  have h₃ := k.bounded (s := s + ⌈b⌉₊) mono m.1 p0 (by positivity) a0
  have key {n : ℝ} (l : |n - b| ≤ 1) : |(n - b) * (r * p)| ≤ |r| * p ∧ n * (ε * p) ≤ (b + 1) * (ε * p) :=
    ⟨by grw [abs_mul, l, abs_mul, abs_of_nonneg p0, one_mul], by gcongr; linarith [le_of_abs_le l]⟩
  have u := key (Nat.abs_floor_sub_le b0); have v := key (Nat.abs_ceil_sub_le b0)
  rw [abs_le] at x y u v ⊢; constructor <;> linarith [mul_nonneg pos.le p0]

variable {P P' A' F K : Type} [OpField F] [Divisors P] [Divisors P'] [Ring A'] [Ring K] [Algebra ℚ K] [BigLength K] {d d' : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex}
  {J : Site ↪ Site} {a b o Φ z z' : Deg H} {e ε l l' : ℝ} {E : Y.Sheaf H} {L : Flat fun _ => E.M} [Consts Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {near} {Z ρ}
  {F' : Tests.Filtration (convex P') d' A'} {w w' : P' → ℝ} {O : Finer.Over (Y.all.deg H)} {V : GrMod O.deg (GenericFibreTheory.Rational.Spaces K)} {y y' : Deg H}
  (Q : Subquotient L J near) (α : Acts F' w w' O (Y.all.cox H) y y') (φ : O.B' →+* ℕ → Y.flat.Fn)

local notation "𝐭" => twists Φ z z'

variable (z z' l l') in
structure Subquotient.Feeds : Prop where
  legs : (0 < l ∧ 0 < l') ∧ y = l • z ∧ y' = l' • z'
  left : ∀ g : Deg H, ∀ s ∈ Y.all.sec g, φ (O.hom (Y.all.of g s)) = fun _ => left Y J s
  right (E : eqns F' w w') : letI g := (α.form E).g; ∃ y ∈ near g, (φ (α.form E).x = fun _ => y) ∧ IsUnit y ∧ ∀ b ∈ Q.good, (Q.K (b + g)).comap (act L b _ y) ≤ Q.K b
  cross (E : eqns F' w w') (h : Deg H) : (degrees E, h) ∈ [((1, 0), z), ((0, 1), z')] → zeros E ⊓ plane w w' (degrees E) = 0 →
    ∃ k, Crosses J near (α.form E).g (φ (α.form E).x 0) h 0 k
  nonneg (E : eqns F' w w') : 0 ≤ (α.form E).g.1
  fibre : ∃ E : eqns F' w w', degrees E = (0, 1) ∧ zeros E ⊓ w' = 0

theorem form_dvd {s t : ℝ} (pos : 0 ≤ z.1) (s0 : 0 ≤ s) (le : s ≤ t) : (O.cox (Y.all.cox H)).form (s • z) ∣ (O.cox (Y.all.cox H)).form (t • z) :=
  ⟨_, (congrArg _ (by module : t • z = s • z + (t - s) • z)).trans (Tests.Cox.form_add _ (smul_nonneg s0 pos) (smul_nonneg (sub_nonneg.2 le) pos))⟩

namespace Subquotient.Feeds
variable {Q α φ} (f : Q.Feeds z z' l l' α φ) (mod : Q.IsModule O φ V)
include f

theorem pole {g : Deg H} (pos : 0 ≤ g.1) : φ ((O.cox (Y.all.cox H)).form g).x = fun _ => 1 :=
  (congrArg φ (ite_eq_left pos)).trans ((f.left g 1 (Y.all.one pos)).trans (by rw [map_one]))

include mod

theorem joint_eq (E) {h : Deg H} (pos : 0 ≤ h.1) (good : b ∈ Q.good ∧ b - (α.form E).g ∈ Q.good ∧ b - h ∈ Q.good) :
    Finer.joint (α.form E) ((O.cox (Y.all.cox H)).form h) V b = Q.joint (α.form E).g (φ (α.form E).x 0) h b := by
  obtain ⟨y, m, e, -⟩ := f.right E
  exact e ▸ mod.joint_eq good.1 (Fin.forall_fin_two.2 good.2) (Fin.forall_fin_two.2 ⟨⟨(α.form E).mem, m, e⟩, ((O.cox _).form h).mem, Q.one pos, f.pole pos⟩)

variable (t : Q.IsTrue a o T Z ρ) (slant : Slant X Φ.1 z.1 z'.1 e)
include t slant

omit mod t slant in
theorem plane_eq (u) : plane y y' u = 𝐭 (0, u.1 * l, u.2 * l') := by
  obtain ⟨-, rfl, rfl⟩ := f.legs
  rw [plane_apply, smul_smul, smul_smul]; simp [twists]

theorem len_le (E) (good : b ∈ Q.good) : RamanujanBound.len (V.obj b) ≤ RamanujanBound.rank (V.act b (b + (α.form E).g) (α.form E).x) := by
  obtain ⟨y, m, e, -, inj⟩ := f.right E
  have up := Q.up good (slant.isConvex (u := (0, (degrees E).1 * l, (degrees E).2 * l')) ⟨le_rfl, mul_nonneg (degrees_nonneg E).1 f.legs.1.1.le, mul_nonneg (degrees_nonneg E).2 f.legs.1.2.le⟩)
  rw [← f.plane_eq, ← α.form_g] at up
  rw [mod.len_eq good, ← mrank_unit (fun _ => b) (fun _ => b + (α.form E).g) fun _ _ => (α.form E).x,
    mod.rank (s := fun _ _ => y) (fun _ => good) (fun _ => up) fun _ _ => by rw [add_sub_cancel_left]; exact ⟨(α.form E).mem, m, e⟩, Subquotient.rank, ex_row, iSup_const, ex_map]
  exact ex_mono le_rfl (inj b good)

variable (legs : AreLegs z z' T) {j : eqns F' w w'} (fibre : degrees j = (1, 0) ∧ zeros j ⊓ w = 0)
include legs fibre

theorem isFast (good : b ∈ Q.good) : IsFast (α.form j) V (b + z) ((O.cox (Y.all.cox H)).form y) := fun ε pos => by
  obtain ⟨⟨l0, -⟩, ey, -⟩ := f.legs
  obtain ⟨k, cross⟩ := f.cross j z (by simp [fibre]) (by simpa [fibre.1] using fibre.2)
  have deg : (α.form j).g = 𝐭 (0, l, 0) := by rw [α.form_g, fibre.1, f.plane_eq (Φ := Φ), one_mul, zero_mul]
  have one : 𝐭 (0, 1, 0) = z := by simp [twists]
  have z0 : 0 ≤ z.1 := one ▸ IsTrue.nonneg slant (by simp [Prod.le_def]) rfl
  filter_upwards [t.eventually_fast slant legs l0 good (by rw [← deg, one, map_zero]; exact cross) pos] with p le n
  have up {c} (x) (p : 0 ≤ x) (e : c = b + 𝐭 (0, x, 0)) : c ∈ Q.good := e ▸ Q.up good (slant.isConvex ⟨le_rfl, p, le_rfl⟩)
  have δ0 := sub_nonneg.2 (Nat.ceil_lt_add_one (a := n * l) (by positivity)).le
  refine ⟨(O.cox (Y.all.cox H)).form (⌈n * l⌉₊ • z), by
    rw [ey, ← Tests.Cox.form_smul _ (smul_nonneg l0.le z0), smul_smul, ← Nat.cast_smul_eq_nsmul ℝ]; exact form_dvd z0 (by positivity) (Nat.le_ceil _), ?_⟩
  have pow : (α.form (p • j)).g = p • 𝐭 (0, l, 0) := by rw [AddChar.map_nsmul_eq_pow, pow_g, deg]
  rw [show b + z + n • ((O.cox (Y.all.cox H)).form y).g + p • (α.form j).g = b + 𝐭 (0, n * l + 1 - ⌈n * l⌉₊, 0) + ⌈n * l⌉₊ • z + p • 𝐭 (0, l, 0) by
    rw [deg, Tests.Cox.form_g, ey]; ext; simp [twists]; ring, ← AddChar.map_nsmul_eq_pow, f.joint_eq mod _ (nsmul_nonneg z0 _)
      ⟨up (n * l + 1 + p * l) (by positivity) (by ext; simp [twists]; ring), up (n * l + 1) (by positivity) (by rw [pow]; ext; simp [twists]; ring),
        up (_ + p * l) (add_nonneg δ0 (by positivity)) (by ext; simp [twists]; ring)⟩, pow, AddChar.map_nsmul_eq_pow, show (α.form j ^ p).x = (α.form j).x ^ p from rfl, map_pow]
  simpa only [one] using! le ⌈n * l⌉₊ _ δ0

end Subquotient.Feeds
end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
