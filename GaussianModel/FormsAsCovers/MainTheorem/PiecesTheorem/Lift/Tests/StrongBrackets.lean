import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Rounding.ReadingUniformModulus

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Prime.Rays

open Prime.Inner Inner.Folding Inner.Folding.Term GaussianFoundations.Laurent Filter Topology Finset Summit.Prime.Strong
open QuaternionForms (Rk)
open Generic (koszul reach)
open Grand.Limit (Divisors)
open Robustness.Ranks (IsRank)
open scoped ENNReal

local notation "Cvx" => Grand.Limit.IsConvex

variable {B : Ground} {P ν : Type} [Divisors P] {d N N' W : ℕ} [NeZero d] [NeZero N] [NeZero N'] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter}

section

variable {K : Type} [OpField K] {V : RamanujanBound.GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} (𝔸 : RamanujanBound.Axes (𝕐.all.deg H) d) (a : Deg H) {X Y X' Y' : Generic.Part V}

local notation "𝐫" => fun T : Finset (Fin (d + 1)) => a + Finset.card T • RamanujanBound.Axes.h 𝔸

abbrev chainsOf (X : Generic.Part V) : Submodule Kᵐᵒᵖ (∀ T, V.obj (𝐫 T)) := .pi .univ fun T => X.row (𝐫 T)

theorem koszul_sum {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] (𝔸 : RamanujanBound.Axes 𝒜 d)
    (M : RamanujanBound.GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)) (a) : letI b (T : Finset (Fin (d + 1))) := a + #T • 𝔸.h; letI D := Generic.matrix M b b fun T U => (RamanujanBound.Koszul.coef 𝔸.cen U T).1
    D.range ≤ D.ker ∧ koszul 𝔸 M a + 2 * Rk D.range ⊥ = ∑ T, RamanujanBound.elen (M.obj (b T)) := by
  rw [← koszul_whole, Submodule.map_top, ← Lift.gauge_rows, show Generic.matrix M _ _ _ = Products.Whole.diff M 𝔸.cen 𝔸.h a from (Lift.block_eq ..).symm]
  have twice : (Products.Whole.diff M 𝔸.cen 𝔸.h a).range ≤ (Products.Whole.diff M 𝔸.cen 𝔸.h a).ker := by rintro _ ⟨v, rfl⟩; exact Model.koszul_koszul ..
  refine ⟨twice, ?_⟩
  rw [← Lift.rank_add_ker (Products.Whole.diff M 𝔸.cen 𝔸.h a), ← QuaternionForms.Gauge.add_of_le (Grand.ParametrisedFamilies.gauge _) twice bot_le]
  simp only [Transport.Frame.gauge_eq]; ring

variable (V) in
set_option maxHeartbeats 400000 in
theorem exists_diff : ∃ D : Module.End Kᵐᵒᵖ (∀ T, V.obj (𝐫 T)), D.range ≤ D.ker ∧ ∀ X Y : Generic.Part V,
    koszul 𝔸 (Y.mod X) a + 2 * Rk ((chainsOf 𝔸 a Y).map D) (chainsOf 𝔸 a X) = Rk (chainsOf 𝔸 a Y) (chainsOf 𝔸 a X) := by
  refine ⟨_, (koszul_sum 𝔸 V a).1, fun X Y => ?_⟩
  rw [← rank_mod Y X 𝐫 𝐫 fun T U => Interior.coef_mem (z := 𝔸.cen) 𝔸.mem a U T, QuaternionForms.Rk.pi]
  exact (koszul_sum 𝔸 (Y.mod X) a).2.trans (sum_congr rfl fun _ _ => (Generic.Part.elen_mod_obj ..).trans (Transport.Frame.gauge_eq ..))

variable {𝔸 a} (fin : ∀ k : ℕ, ∀ U Z : Submodule Kᵐᵒᵖ (V.obj (a + k • 𝔸.h)), Rk U Z ≠ ∞)

include fin

theorem koszul_rows (e : ∀ k ≤ d + 1, X.row (a + k • 𝔸.h) = X'.row _ ∧ Y.row (a + k • 𝔸.h) = Y'.row _) : koszul 𝔸 (Y.mod X) a = koszul 𝔸 (Y'.mod X') a := by
  obtain ⟨D, -, sum⟩ := exists_diff V 𝔸 a
  replace e (T : Finset (Fin (d + 1))) := e T.card (by simpa using T.card_le_univ)
  have k := sum X Y
  rw [show chainsOf 𝔸 a X = chainsOf 𝔸 a X' from congrArg (Submodule.pi _) (funext (e · |>.1)),
    show chainsOf 𝔸 a Y = chainsOf 𝔸 a Y' from congrArg (Submodule.pi _) (funext (e · |>.2))] at k
  exact (ENNReal.add_left_inj (ENNReal.add_ne_top.1 ((k.trans (QuaternionForms.Rk.pi ..)).trans_ne (ENNReal.sum_ne_top.2 fun T _ => fin T.card _ _))).2).1 (k.trans (sum X' Y').symm)

theorem koszul_between (l : ∀ k : ℕ, X.row (a + k • 𝔸.h) ≤ Y.row _) : koszul 𝔸 (Y.mod X) a ≤ koszul 𝔸 (Generic.Part.mod ⊤ X) a + koszul 𝔸 (Generic.Part.mod ⊤ Y) a := by
  obtain ⟨D, twice, sum⟩ := exists_diff V 𝔸 a
  have le : chainsOf 𝔸 a X ≤ chainsOf 𝔸 a Y := Submodule.pi_mono fun _ _ => l _
  have top : chainsOf 𝔸 a (⊤ : Generic.Part V) = ⊤ := Submodule.pi_top _
  replace fin (U Z : Submodule Kᵐᵒᵖ (∀ T, V.obj (𝐫 T))) : Rk U Z ≠ ∞ := ne_top_of_le_ne_top ((QuaternionForms.Rk.pi (fun _ => ⊤) fun _ => ⊥).trans_ne (ENNReal.sum_ne_top.2 fun T _ => fin T.card ⊤ ⊥))
    (QuaternionForms.Rk.mono (by simp) (by simp))
  have one := sum X Y; have two := sum X ⊤; have three := sum Y ⊤
  rw [top] at two three
  generalize chainsOf 𝔸 a X = U, chainsOf 𝔸 a Y = Z at le one two three
  have key : Rk (.map D ⊤) U + Rk (.map D ⊤) Z ≤ Rk ⊤ Z + Rk (Z.map D) U := by
    grw [QuaternionForms.Gauge.triangle _ (.map D ⊤) (Z.map D) U, add_right_comm, QuaternionForms.Rk.map_map, ← QuaternionForms.Gauge.sup_self Rk (.map D ⊤) Z, sup_comm _ Z,
      ← QuaternionForms.Gauge.add_of_le _ (le_top (a := Z ⊔ .map D ⊤)) le_sup_left]
    exact add_le_add_left (add_le_add_left (QuaternionForms.Gauge.anti_right _ (sup_le_sup_left (LinearMap.map_le_range.trans twice) _)) _) _
  rw [← QuaternionForms.Gauge.add_of_le _ le_top le, ← one] at two
  refine ENNReal.le_of_add_le_add_right (a := 2 * (Rk ⊤ Z + Rk (Z.map D) U)) (ENNReal.mul_ne_top (by simp) (by simp [fin])) (.trans (le_of_eq ?_) (add_le_add_right (mul_le_mul_right key 2) _))
  exact .trans (by ring) ((congrArg₂ (· + ·) two three).symm.trans (by ring))

end

variable [Fintype ν] [DecidableEq ν] {𝔸 : ν → Window 𝕐 H d} {R Q : Inner 𝕐 H A} {h : B.SplitsAt tripleUltrafilter} {g : ν → Deg H} {F : Q.Folding fun l : Finset (Fin (d + 1)) × ν => g l.2 + #l.1 • (𝔸 l.2).h}
  {p : Q.Poles h} {f : 𝕐.C →ₒ B.E} {Θ : Ray 𝕐 H N} {Θ' : Ray 𝕐 H N'} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {c : B.Cell tripleUltrafilter} (S : F.Term p R f Θ W)

structure Dials where
  (K n k N N' rim : ℕ)
  (a G x ε C l L : ℝ)

variable {S} {Z : Bool → c.Sub} {U : ∀ m, Bool → Generic.Part (Q.module h c m)} {η : ℝ}

variable (S Θ' Z U) in
structure Shown (D : Dials) (r : ℕ × ℕ) (v e W' : Deg H) (s : 𝕐.Ring) (ℓ η : ℝ) : Prop where
  isTrue : S.tuple.IsTrue c ⊤ ∧ ∀ i, S.tuple.IsTrue c (Z i)
  ext (m i) : Lift.Extends F p (Z i m) (U m i)
  le (m) (a : Deg H) : Cvx a.1 → (U m false).row a ≤ (U m true).row a
  short : ∀ᶠ m in Θ.D.𝒰, ∀ i, ∀ j ∈ Icc 1 N, koszul Θ.𝔹 ((⊤ : Generic.Part _).mod (U m i)) (j • Θ.𝔹.h + S.o) ≤ .ofReal η
  fine : ∀ᶠ m in Θ.D.𝒰, ∀ y ∈ Icc (D.k + (d + 2)) D.rim, (∀ i, koszul Θ.𝔹 ((⊤ : Generic.Part _).mod (U m i)) (y • v + S.o) ≤ .ofReal η) ∧
    ∀ X Y : Submodule (Op (c.Λ m).L)ᵐᵒᵖ ((Q.module h c m).obj (y • v + S.o)), Rk X Y ≤ .ofReal ℓ
  long : ∀ᶠ m in Θ.D.𝒰, ∀ j ∈ Icc 1 N', koszul Θ'.𝔹 ((⊤ : Generic.Part _).mod (U m true)) (j • Θ'.𝔹.h + S.o) ≤ .ofReal η
  size (m) : ∀ j ∈ Icc 1 D.K, Rk ⊤ ((U m true).row (j • Θ'.𝔹.h + S.o)) ≤ .ofReal ℓ
  grid : ∀ᶠ m in Θ.D.𝒰, IsGrid ((⊤ : Generic.Part _).mod (U m true)) D.k r v e S.o η ℓ
  dies : ∀ᶠ m in Θ.D.𝒰, ∀ j ∈ Icc 1 D.rim, letI b := j • Θ.𝔹.h + S.o
    Rk (((U m true).row b).map ((Q.module h c m).act b (b + W') (𝕐.all.of W' s)).hom) ((U m false).row _) ≤ .ofReal η

variable (S) in
structure Gauges (T : IsAlong R p f Θ') (D : Dials) (v W' : Deg H) (s : 𝕐.Ring) (ℓ : ℝ) (σ : c.Sub → c.Sub → ℝ) where
  O : CellChoice f c
  ρ : (S.weak O).FiniteModuleReading (D.K + 2 * d + 2)
  more : (T.weak S O).FiniteModuleReading (D.K + 2 * d + 2) × (T.weak S O).FiniteModuleReading (reach d) × ((T.ready.twist S.cv).weak c).FiniteModuleReading (reach d)
  β : ℕ → Lift.Bounds (Deg H)
  tame : Gives more.2.2 fun m => (β m).Hold (Θ'.D.κ m) (Θ'.D.h m)
  τ : Robustness.Values.Ground (fun _ => H) O.𝕋 → ℝ
  eq (X Y) : σ X Y = -τ (ρ.mod (S.sub O Y) (S.sub O X))
  μ : O.StrongRankData D.K Θ'.D D.C D.l D.L D.ε Θ'.Φ
  V : ℕ → Deg H
  killed : ∀ᶠ m in Θ.D.𝒰, IsKilled S O m (V m) ∧ Transport.AreSmall 𝕐 {(V m).1} ((D.n : ℝ)⁻¹ • Θ.D.h m)
  rank : IsRank Θ.D.𝒰 (L := fun m => Robustness.Values.stage (O.𝕋 m) (Θ.D.ample m) (bare 𝕐 H)) (D.K + 2 * d + 2) τ
  rank' : IsRank Θ.D.𝒰 (L := fun m => Robustness.Values.stage (O.𝕋 m) (Θ'.D.ample m) (bare 𝕐 H)) (D.K + 2 * d + 2) (μ.τ (-1))
  edge {Z : Bool → c.Sub} {U r e η} : 0 < η → Shown (Θ' := Θ') S Z U D r v e W' s ℓ η → |τ (ρ.mod (S.sub O (Z true)) (S.sub O (Z false)))| ≤ D.a + D.G * η
  agree : Agrees (𝕋 := O.𝕋) Θ.D.𝒰 D.n D.k Θ.D.h (Θ'.D.h - Θ.D.h) V D.x D.ε τ (μ.τ (-1))

end FormsAsCovers.Summit.Prime.Rays
