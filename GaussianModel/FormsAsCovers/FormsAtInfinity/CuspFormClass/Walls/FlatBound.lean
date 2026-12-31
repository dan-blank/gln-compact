import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.PointsToComplexes
import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Walls.WeightTransfer

namespace FormsAsCovers.Infinity.True.Wall

open Tests Space Sheaves Filter Topology Finset Near.Arch
open FormsAsCovers.Infinity.Norm (Setup)
open Near (NormOn)
open MvPolynomial (X)

variable {P : Type} {Y : Space P} {m q : ℕ} {E G V : P → ℝ} {θ : ℝ}

theorem layer_mono {T : Sheaves P} {K z z' G G' v B m c d d'} (h : Layer T K z G v B m c d) (a : ∀ M, T.LiesOn z M → T.LiesOn z' M)
    (b : ∀ M, T.LiesOn G M → T.LiesOn G' M) (le : d ≤ d') : Layer T K z' G' v B m c d' :=
  ⟨fun p l d => (h.piece p l d).imp_left (b _), fun p q e x y f => (h.split p q e x y ⟨f.1, f.2, fun i => f.3 (b _ i), fun i j => f.4 (b _ i) (a _ j)⟩).trans (by have := f.2.2; gcongr),
    fun p q e x y f => (h.swap p q e x y ⟨f.1, f.2, fun i => f.3 (i.imp_left (b _)), fun i j => f.4 (i.imp_left (b _)) (a _ j)⟩).trans (by have := f.2.2; gcongr)⟩

structure IsFlat (Y : Space P) (z E G : P → ℝ) : Prop where
  concave : -G ∈ Y.Convex
  le : G ≤ E
  flat : Y.FlatOn {p | 0 < G p + z p} (E ⊔ 0)

structure DominatesDeepParts (F : Setup Y) (W E : P → ℝ) : Prop where
  concave : -E ∈ Y.Convex
  le : E ≤ W
  dom : ∃ q : ℕ, ∀ l : ℕ, F.Dom ((l + 2) ^ q) ((E - (l : ℝ) • F.z) ⊔ 0)

set_option maxHeartbeats 400000 in
theorem Data.exists_layer (S : Data Y) (k : DominatesDeepParts S.F S.W E) (eD : S.D = E ⊔ 0) (cG : -G ∈ Y.Convex) (le : G ≤ E) (one : 1 ≤ S.L) (pθ : 0 < θ) (lθ : θ ≤ 1) :
    ∃ q : ℕ, ∀ᶠ x in S.late, ∀ n M, x.s ≤ (S.C n)⁻¹ → x.T.LiesOn G M →
      letI c := x.T.mass M / (n + 1) + S.C n * x.T.mass (x.T.cone (θ • S.D) M)
      ∃ B, Layer x.T S.L S.F.z (G ⊓ S.deep x.l) (θ • S.D) B (S.L * x.T.mass M) c ((x.l + 2) ^ q * (S.L * x.T.mass M)) ∧
        ∀ φ b a, 0 < b → HasNormsOnClassAndDivisor x.T S.F.z (x.T.LiesOn G) b a φ → |φ M - φ (B (θ • S.D))| ≤ S.L * a * x.T.mass M + b * c := by
  obtain ⟨q, dom⟩ := k.dom
  obtain ⟨r, r₀, r₁, r₂⟩ := ((Polar.convex_divisor_aux_of_bounded fun _ => 2).and ((Polar.convex_divisor_aux_of_bounded (·)).and (Polar.convex_divisor_aux_of_bounded fun R => (4 * R) ^ q * S.F.R))).exists
  have concavity (l j : ℕ) : -(θ • E - (j : ℝ) • (θ * l) • S.F.z) ∈ Y.Convex := by
    convert add_mem (Y.Convex.smul_mem pθ.le k.concave) (Y.Convex.smul_mem (by positivity : 0 ≤ j * (θ * l)) S.band.convex) using 1; module
  have nef {u} (c : -u ∈ Y.Convex) := (eventually_nef c).and (eventually_nef (Y.sup_mem c (zero_mem _)))
  refine ⟨r * ⌈S.L⌉₊, ?_⟩
  filter_upwards [S.rich (eventually_nef S.band.convex), S.isLong, S.layered, S.depth (Q := fun l _ => 0 < l) ((eventually_gt_atTop 0).mono fun _ h => .of_forall fun _ => h),
    S.theories (eventually_countable_forall.2 fun l => Near.Arch.eventually_dom (dom l) (by positivity)),
    S.rich (eventually_countable_forall.2 fun l => eventually_countable_forall.2 fun j => (nef (concavity l j)).and
      (nef (neg_inf (θ • G) _ ▸ Y.sup_mem (smul_neg θ G ▸ Y.Convex.smul_mem pθ.le cG) (concavity l j))))] with ⟨T, s, l⟩ cz long layers pl dom nef n M small on
  dsimp only at *
  have two : (2 : ℝ) ≤ l + 2 := by simp
  have pos (u : P → ℝ) : θ • u ⊔ 0 = θ • (u ⊔ 0) := by ext; simp [mul_max_of_nonneg _ _ pθ.le]
  have shrink {R u} (d : T.Dom R u) : T.Dom R (θ • u) := by simpa using d.smul ((abs_of_pos pθ).trans_le lθ)
  have := S.F.one_le; have := T.mass_nonneg M
  obtain ⟨B, layer, whole⟩ := layers.flat (z := (θ * l) • S.F.z) (A := θ • E) (G := θ • G) (M := M) (R := (l + 2) ^ r) n
    (T.Nef.smul_mem (by positivity) cz) (smul_nonneg (by positivity) S.F.nonneg) (smul_le_smul_of_nonneg_left le pθ.le) (r₀ _ two)
    (fun j => by rintro _ (rfl | rfl); exacts [(nef l j).1, (nef l j).2]) (by rw [pos, ← eD]; exact shrink (long.point.mono small))
    (mul_smul θ (l : ℝ) S.F.z ▸ shrink (((long.fibre.mono long.le_one).smul le_rfl).mono ((r₁ _ two).trans' (by simp))))
    (fun j le => by
      rw [show θ • E - (j : ℝ) • (θ * l) • S.F.z = θ • (E - ((j * l : ℕ) : ℝ) • S.F.z) by push_cast; module, pos]
      exact shrink ((dom _).mono ((r₂ _ two).trans' (by gcongr; grw [le]; push_cast; linarith))))
    (on.of_le θ⁻¹ fun _ _ => (inv_mul_cancel_left₀ pθ.ne' _).ge)
  rw [pos, ← eD] at layer whole
  refine ⟨B, layer_mono layer (fun _ h => h.of_smul) (fun _ h => h.of_le θ fun p _ => ?_) (by rw [pow_mul]; gcongr _ * ?_; exact le_mul_of_one_le_left ‹_› one), fun φ b a pb f => ?_⟩
  · dsimp [Data.deep]; rw [mul_min_of_nonneg _ _ pθ.le]; exact min_le_min_left _ (by linarith [mul_le_mul_of_nonneg_left (k.le p) pθ.le])
  have scale {x y : ℝ} : |b⁻¹ * x| ≤ y ↔ |x| ≤ b * y := by rw [abs_mul, abs_inv, abs_of_pos pb, inv_mul_le_iff₀ pb]
  have := whole (b⁻¹ • φ) (a / b) ⟨f.1.smul _, ⟨zero_le_one, div_nonneg f.2.2 pb.le⟩, fun i => scale.2 (by simpa using f.3 i.of_smul),
    fun i z => scale.2 ((f.4 i.of_smul z.of_smul).trans_eq (by field_simp))⟩
  exact (scale.1 ((congrArg _ (mul_sub ..)).trans_le this)).trans_eq (by field_simp)

section

variable {F : Setup Y} {Z : Y.Convex} {τ W : P → ℝ} {π : Patches P} {K : ℝ} {Φ : Ultrafilter P → ℝ → List (Norm.Term F (m + 1)) → Prop} {ζ : ℕ → Tests.Poly P}
  (s : Sound q F Z τ V W (E ⊔ 0) π K) (pt : Pointwise m F Z τ V W π Φ) (h : IsFlat Y F.z E G)
include s h

theorem cls_flat {U : Ultrafilter P} (on : ∀ᶠ p in U, 0 < G p) : F.cls (F.near F.z U) (X (E ⊔ 0)) = 0 := by
  have near := near_of (F := F) (add_mem (neg_mem_iff.1 (Space.mem_div h.concave)) s.band.dz) (on.mono fun _ p => le_add_of_nonneg_left p.le)
  have semi {u} : Y.ConvexOn {p | 0 < G p + F.z p} u → F.Semi (F.near F.z U) u := fun ⟨_, c, e⟩ => (semi_of_convex c).congr (near.mono e)
  exact Setup.Flat.cls (h.flat.imp semi semi) s.tame

include pt

end

variable {F : Setup Y} {Z : Y.Convex} {τ W D : P → ℝ} {π : Patches P} {K L B c : ℝ} {C : ℕ → ℝ} {ζ : ℕ → Tests.Poly P}

theorem theories_wider : F.theories ≤ (wider F).theories := le_inf inf_le_left <| le_principal_iff.2 <| F.fits.mono fun T f =>
  ⟨f.dim, by convert add_mem f.nef T.nef using 1; dsimp; module, f.thick⟩

theorem of_long {Q : ℕ → Sheaves P → Prop} (h : ∀ N, ∀ᶠ T in (long N (wider F) Z).theories, Q N T) :
    ∀ᶠ T in F.theories, ∀ s > 0, s ≤ c → T.Dom s (c • Z.1) → ∃ N : ℕ, c / (2 * s) ≤ N + 1 ∧ Q N T := by
  filter_upwards [F.rich (eventually_countable_forall.2 fun N => eventually_inf_principal.1 (h N)), F.fits, F.rich (eventually_nef Z.2)] with T all fits nef s ps le dom
  obtain ⟨N, e⟩ := Nat.exists_eq_add_one.2 (Nat.floor_pos.2 ((one_le_div ps).2 le))
  obtain ⟨up, low⟩ := (Nat.floor_eq_iff' N.succ_ne_zero).1 e
  push_cast at up low
  refine ⟨N, by rw [mul_comm, ← div_div]; linarith [N.cast_nonneg (α := ℝ)], all N ⟨fits.dim, ?_, fits.thick⟩⟩
  convert add_mem (add_mem fits.nef (T.Nef.smul_mem (inv_pos.2 ps).le dom.2)) (T.Nef.smul_mem (sub_nonneg.2 up) nef) using 1
  ext; simp; field_simp; ring

variable (C) in
abbrev data {F : Setup Y} (s : Sound q F Z τ V W D π K) (pK : 0 < K) (one : 1 ≤ L) : Data Y := ⟨F, τ, W, D, K, L, C, s.band, s.div.1, pK, one_pos.trans_le one⟩

end FormsAsCovers.Infinity.True.Wall
