import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Cells.UniformModulus
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.QuotientKernelBounds

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over Matrix NearSectionPair
open Grand.Limit (Divisors)

local notation "Cv" => Grand.Limit.IsConvex

variable {P F ρ ι : Type} [Divisors P] [OpField F] [Fintype ρ] [DecidableEq ρ] {d p q : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {B : Ground} {A : B.Tame tripleUltrafilter} {ε t : ℝ}

section
variable {M Q : Y.Mod H} {a b : Deg H} {s : Y.Ring}

theorem le_of_loss (h : IsPlain M) (l : loss M a b s ≤ ε) : dim M a ≤ reach M a b s + ε := by
  have := h.space; have k := mass_map (Over.mul M a b s).hom ⊤
  rw [Submodule.map_top, top_inf_eq] at k
  exact k.ge.trans (add_le_add le_rfl ((le_add_of_nonneg_right ENNReal.toReal_nonneg).trans l))

variable [∀ a, IsLat Y.C (M.obj a)] (Z : Products.GradedSubmodules M)

omit [∀ a, IsLat Y.C (M.obj a)] in
theorem Rk_quot (a) (U) : Rk (⊤ : Submodule Y.Cᵐᵒᵖ ((Products.GradedSubmodules.quot Z).obj a)) U = Rk ⊤ (U.comap (Z.1 a).mkQ) := (Rk.comap_eq (Z.1 a).mkQ_surjective ⊤ U).symm

theorem length_quot_ne_top (a) : RamanujanBound.elen ((Products.GradedSubmodules.quot Z).obj a) ≠ ⊤ := (Rk_quot Z a ⊥).trans_ne (Rk_finite _ _)

theorem dim_quot_le (a) : dim (Products.GradedSubmodules.quot Z) a ≤ dim M a := ENNReal.toReal_mono (Rk_finite _ _) ((Rk_quot Z a ⊥).trans_le (Rk.anti_right bot_le))

variable {Z} in
theorem coker_multiple {w} (m : IsMultiple (Y := Y) w (Products.GradedSubmodules.quot Z) Q) (h : IsPlain Q) (w0 : 0 ≤ w) (ε0 : 0 ≤ ε) (l : Rk ⊤ (Over.mul M a b s).hom.range ≤ .ofReal ε) :
    Rk ⊤ (Over.mul Q a b s).hom.range ≤ .ofReal (w * ε) := by
  have := h.space
  have e {Q : Y.Mod H} (fin : RamanujanBound.elen (Q.obj b) ≠ ⊤) : (Rk ⊤ (Over.mul Q a b s).hom.range).toReal = dim Q b - reach Q a b s := by
    have k := Rk.add_of_le (le_top (a := (Over.mul Q a b s).hom.range)) bot_le
    obtain ⟨i, j⟩ := ENNReal.add_ne_top.1 (k.trans_ne fin)
    exact eq_sub_of_add_eq ((ENNReal.toReal_add i j).symm.trans (congrArg _ k))
  rw [ENNReal.le_ofReal_iff_toReal_le (Rk_finite _ _) (by positivity), e (h.isOver b).finite, m.dim, m.reach, ← mul_sub, ← e (length_quot_ne_top Z b), Rk_quot]
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal ε0 ((Rk.anti_right (by rintro _ ⟨v, rfl⟩; exact ⟨(Z.1 a).mkQ v, rfl⟩)).trans l)) w0

end

variable [NeZero d] {𝔉 : Products.Lat.Frame ι X H} (W : Products.Lat.Stage 𝔉) {μ : ℝ} (pos : μ ∈ Set.Ioc 0 1) (K : ℝ)

variable (Y) in
structure AreLegs (G u v : Deg H) : Prop where
  pencil : Generic.IsPencil Y u ∧ Generic.IsPencil Y v
  flat : Generic.IsPencil Y.flat u ∧ Generic.IsPencil Y.flat v
  twice (i : ℕ) : Ends.IsPencil Y (2 ^ i • u) ∧ Ends.IsPencil Y (2 ^ i • v)
  big : X.IsBig G
  nonneg : 0 ≤ (u + v).1
  le : (u + v).1 ≤ K • G.1 ∧ Cv (K • G - (u + v)).1

omit [NeZero d] in
theorem isPencil_leg (Y : X.Over) {n₀} {φ : X.E n₀} {u : Deg H} (c : Cv u.1) (h : ∀ p, u.1 p = max 0 (X.val n₀ p φ)) : Generic.IsPencil Y u := ⟨c, Products.Lat.unit Y φ, (d + 1 : ℝ) ^ 2 • u, by
  have top (p) : IsGreatest (.range fun j => X.val n₀ p (![0, φ] j)) (u.1 p) := ⟨by simp [h, le_total], Set.forall_mem_range.2 (by simp [h])⟩
  convert! Products.Lat.divides_units Y top using 1
  ext1 j; fin_cases j <;> simp⟩

omit [NeZero d] in
theorem AreLegs.of {n₀} {φ ψ : X.E n₀} {G u v : Deg H} (c : Cv u.1 ∧ Cv v.1) (x : ∀ p, u.1 p = max 0 (X.val n₀ p φ)) (y : ∀ p, v.1 p = max 0 (X.val n₀ p ψ)) (big : X.IsBig G)
    (le : (u + v).1 ≤ K • G.1 ∧ Cv (K • G - (u + v)).1) : AreLegs Y K G u v :=
  have two {u : Deg H} {φ} (i : ℕ) (c : Cv u.1) (x : ∀ p, u.1 p = max 0 (X.val n₀ p φ)) : Ends.IsPencil Y (i • u) :=
    (isPencil_leg Y (φ := i • φ) (u := i • u) ((convex P).Convex.nsmul_mem c i) fun p => by simp [x, mul_max_of_nonneg]).imp_right fun ⟨_, h⟩ => ⟨_, h⟩
  ⟨⟨isPencil_leg _ c.1 x, isPencil_leg _ c.2 y⟩, ⟨isPencil_leg _ c.1 x, isPencil_leg _ c.2 y⟩, fun _ => ⟨two _ c.1 x, two _ c.2 y⟩, big,
    fun p => add_nonneg ((le_max_left ..).trans (x p).ge) ((le_max_left ..).trans (y p).ge), le⟩

theorem exists_dim : ∃ V ≥ (0 : ℝ), ∀ᶠ n in 𝔉.𝒰, ∀ a : Deg H, Cv a.1 → Cv (K • 𝔉.deg 1 n - a).1 → dim (W.M n) a ≤ V * W.unit n :=
  (W.eventually_kernels K).exists.elim fun _ h => ((eventually_ge_atTop 0).and h).exists.imp fun _ => .imp_right (·.mono fun _ h a x y => (h a x y).1)

include pos

end FormsAsCovers.Summit.Prime.Yoneda
