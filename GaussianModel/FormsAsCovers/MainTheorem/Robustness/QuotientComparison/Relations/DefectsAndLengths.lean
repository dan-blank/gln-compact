import GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Conversion.FromTupleRows
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Pairs.Main
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Constants.CommutingSections
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.AlmostIsomorphicModules

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Robustness.Compare

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Finset Summit.Prime Summit.Prime.Strong
open Robustness.Link (kos differential gauge_le)

variable {P K L ι : Type} [Grand.Limit.Divisors P] [OpField K] [OpField L] {d k : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {a b h : Deg H}
  {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {x : Fin k → Subring.center (Y.all.Alg H)}

theorem differential_eq : differential M x h a = Generic.matrix M (a + #· • h) (a + #· • h) fun U T => (Koszul.coef x T U).1 := rfl

open Summit.Products in
theorem diff_twice {z : Fin k → Subring.center (Y.all.Alg H)} {e : Deg H} (deg : ∀ i, (z i).1 ∈ Y.all.deg H e) (v) : Whole.diff M z e a (Whole.diff M z e a v) = 0 := funext fun T => Whole.of_injective <| by
  have := congrFun (Whole.d_of (M := M) deg (Whole.diff M z e a v)) T
  rw [← Whole.d_of deg, Koszul.d_d] at this; simpa only [Pi.zero_apply, map_zero] using this.symm

theorem kos_add (deg : ∀ i, (x i).1 ∈ Y.all.deg H h) :
    kos Rk M x h a + 2 * Rk (differential M x h a).range ⊥ = ∑ U : Finset (Fin k), Rk (⊤ : Submodule Kᵐᵒᵖ (M.obj (a + #U • h))) ⊥ := by
  rw [two_mul, ← add_assoc, kos, Rk.add_of_le (by rintro _ ⟨v, rfl⟩; exact diff_twice deg v) bot_le, add_comm, Rk.range_add_ker, ← Rk.pi, Submodule.pi_top, Submodule.pi_univ_bot]

theorem coef_mem (m : ∀ i, (x i).1 ∈ Y.all.deg H h) (V U) : (Koszul.coef x U V).1 ∈ Y.all.deg H (a + #U • h - (a + #V • h)) := by
  rw [RamanujanBound.Koszul.coef, AddSubmonoidClass.coe_finsetSum]; refine sum_mem fun i n => ?_
  split_ifs with e; swap; · exact zero_mem _
  rw [← card_erase_add_one n, e, show a + (#V + 1) • h - (a + #V • h) = h by module]; exact zsmul_mem (m i) _

theorem kos_pi [Fintype ι] [DecidableEq ι] (M : ι → GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)) (deg : ∀ i, (x i).1 ∈ Y.all.deg H h) :
    kos Rk (piMod M) x h a ≤ ∑ l, kos Rk (M l) x h a := by
  have eq v l T : differential (piMod M) x h a v T l = differential (M l) x h a (v · l) T := by
    simp only [differential_eq, Generic.matrix, LinearMap.pi_apply, LinearMap.sum_apply]
    exact (Finset.sum_apply ..).trans (sum_congr rfl fun U _ => Pairs.pi_act (coef_mem deg U T) (v U) l)
  refine le_trans (b := Rk (.pi .univ fun l => (differential (M l) x h a).ker) (.pi .univ fun l => (differential (M l) x h a).range))
    (gauge_le Rk (LinearMap.pi fun l => .piMap fun U : Finset (Fin k) => (.proj l : (piMod M).obj (a + #U • h) →ₗ[Kᵐᵒᵖ] (M l).obj _))
    fun v m => ⟨fun l _ => funext fun T => (eq v l T).symm.trans (congrFun (congrFun (show _ = _ from m) T) l), fun m => ?_⟩)
    (Rk.pi (fun l => (differential (M l) x h a).ker) fun l => (differential (M l) x h a).range).le
  choose w e using fun l => m l trivial
  exact ⟨fun T l => w l T, funext fun T => funext fun l => (eq ..).trans (congrFun (e l) T)⟩

theorem socle_le {y : Fin k → Subring.center Y.Ring} (mem : ∀ i, (y i).1 ∈ Y.all.sec h) :
    socle M a h ≤ ⨅ i, (hit M a (a + h) (y i)).ker ∧ Rk (⨅ i, (hit M a (a + h) (y i)).ker) ⊥ ≤ kos Rk M (Y.all.cen h <| y ·) h a :=
  ⟨le_iInf fun i => iInf_le_of_le ⟨_, mem i⟩ le_rfl, by simp only [hit, add_sub_cancel_left]; exact StrongRankDescent.socle_le_kos (Y.all.cen h <| y ·) (by simp) (by simp)⟩

theorem common_move {y : Fin k → Y.Ring} (mem : ∀ i, y i ∈ Y.all.sec h) (z : Subring.center Y.Ring) (m : z.1 ∈ Y.all.sec ↑(b - a)) : Rk (⨅ i, (hit M b (b + h) (y i)).ker) ⊥ ≤
    Rk ⊤ (hit M a b z).range + (k * Rk (hit M (a + h) (b + h) z).ker ⊥ + Rk (⨅ i, (hit M a (a + h) (y i)).ker) ⊥) := by
  refine (Rk.triangle _ ((hit M a b z).range ⊓ ⨅ i, (hit M b (b + h) (y i)).ker) _).trans (add_le_add ((Rk.inf_self ..).trans_le (Rk.mono_left le_top)) ?_)
  rw [← Submodule.map_comap_eq, Rk.map_left]
  refine (Rk.anti_right bot_le).trans ((Rk.triangle ..).trans (add_le_add (rk_iInf (U' := ⊥) (hit M a (a + h) <| y ·) fun i => Rk.mono_left (Submodule.map_le_iff_le_comap.2 fun v n => ?_)) le_rfl))
  exact (sectionAction_comm z m (Summit.Model.Over.mem_step (mem i) a) (by abel) v).trans ((Submodule.mem_iInf _).1 (Submodule.mem_comap.1 n) i)

theorem fills_le {x : Fin (k + 1) → Subring.center (Y.all.Alg H)} (G : Products.GradedSubmodules M) :
    Rk ⊤ (G.1 (a + (k + 1) • h)) ≤ kos Rk M x h a + (k + 1) * Rk ⊤ (G.1 (a + k • h)) := by
  have key : Rk ⊤ (G.1 (a + #(univ : Finset (Fin (k + 1))) • h)) ≤ kos Rk M x h a + ∑ i : Fin (k + 1), Rk ⊤ (G.1 (a + #(univ.erase i) • h)) := by
    let f : (∀ i : Fin (k + 1), M.obj (a + #(univ.erase i) • h)) →ₗ[Kᵐᵒᵖ] M.obj (a + #(univ : Finset (Fin (k + 1))) • h) := ∑ i, Koszul.sign i univ • (M.act _ _ (x i)).hom ∘ₗ .proj i
    have val v : f v = ∑ i, Koszul.sign i univ • (M.act _ _ (x i)).hom (v i) := LinearMap.sum_apply ..
    refine (Rk.triangle _ (.map f (.pi .univ fun _ => ⊤)) _).trans (add_le_add (gauge_le Rk (.single Kᵐᵒᵖ (fun U : Finset (Fin (k + 1)) => M.obj (a + #U • h)) univ) fun v _ => ⟨?_, ?_⟩) ?_)
    · exact funext fun T => (Products.Whole.diff_apply ..).trans (sum_eq_zero fun i _ => by
        rw [LinearMap.coe_single, Pi.single_eq_of_ne (ne_of_mem_of_not_mem' (mem_univ i) (notMem_erase i T)).symm, map_zero, smul_zero])
    · rintro ⟨w, e⟩
      exact ⟨fun _ => w _, fun _ _ => trivial, (val _).trans ((Products.Whole.diff_apply (M := M) ..).symm.trans ((congrFun e univ).trans (Pi.single_eq_same ..)))⟩
    rw [← Rk.pi, Rk.map_left]
    refine Rk.anti_right fun v m => ?_
    rw [Submodule.mem_comap, val]; exact sum_mem fun i _ => zsmul_mem (Submodule.mem_comap.1 (G.2 _ _ _ (m i trivial))) _
  have less (i : Fin (k + 1)) : Rk ⊤ (G.1 (a + #(univ.erase i) • h)) = Rk ⊤ (G.1 (a + k • h)) := congrArg (fun n : ℕ => Rk ⊤ (G.1 (a + n • h))) (by simp)
  exact (congrArg (fun n : ℕ => Rk ⊤ (G.1 (a + n • h))) (card_fin _)).ge.trans (key.trans_eq (by simp [less]))

end FormsAsCovers.Summit.Robustness.Compare

namespace FormsAsCovers.Summit.Prime.Inner.Folding.Term

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Finset Maass Matrix Summit.Prime.Strong Summit.Weak.Cone
open Ground.Cell (limit)
open Robustness.Compare (hit kos_add coef_mem differential_eq)
open Robustness.Link (kos differential)
open Pairs

local notation "Cvx" => Grand.Limit.IsConvex

variable {B : Ground} {P ν : Type} [Limit.Divisors P] {d N W m : ℕ} [NeZero d] [NeZero N] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} [Fintype ν] [DecidableEq ν]
  {𝔸 : ν → Window 𝕐 H d} {R Q : Inner 𝕐 H A} {h : B.SplitsAt tripleUltrafilter} {g : ν → Deg H} {F : Q.Folding fun l : Finset (Fin (d + 1)) × ν => g l.2 + #l.1 • (𝔸 l.2).h} {p : Q.Poles h}
  {f : 𝕐.C →ₒ B.E} {Θ : Ray 𝕐 H N} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {c : B.Cell tripleUltrafilter} {X Y : c.Sub} {a : Deg H} {η : ℝ}
  {S : F.Term p R f Θ W} (O : CellChoice f c) (x : S.tuple.IsTrue c X) (y : S.tuple.IsTrue c Y)

local notation "𝐝" i:max => g (Prod.snd i) + #(Prod.fst i) • Window.h (𝔸 (Prod.snd i))

include x y

theorem length_le (q : Cvx a.1) {i : Finset (Fin (d + 1)) × ν} (e : a + S.o = g i.2 + #i.1 • (𝔸 i.2).h) :
    Rk ((S.sub O Y m).row a) ((S.sub O X m).row a) ≤ .ofReal (exc (Y m) (X m)) := by
  rw [S.Rk_sub O X Y m q, e, sum_eq x y, ← ENNReal.ofReal_toReal ((Q.cone h c m).ne_top (F.isConvex i) ((F.parts p Y m).row _) ((F.parts p X m).row _))]
  exact ENNReal.ofReal_le_ofReal (single_le_sum (f := fun l : Finset (Fin (d + 1)) × ν => (Rk ((F.parts p Y m).row (g l.2 + #l.1 • (𝔸 l.2).h)) ((F.parts p X m).row _)).toReal)
    (fun _ _ => ENNReal.toReal_nonneg) (mem_univ i))

set_option maxHeartbeats 800000 in
theorem kos_le (l : X ≤ Y) (o : S.tuple.cellKoszulLength c X Y < η) : ∀ᶠ m in hyperfilter ℕ, ∀ k (a : Deg H), Cvx a.1 → Cvx (𝔸 k).h.1 → a + S.o = g k →
    kos Rk ((S.sub O Y m).mod (S.sub O X m)) (𝕐.all.cen (𝔸 k).h <| S.x k ·) (𝔸 k).h a ≤ .ofReal η := ((Tuple.tendsto_homology h x y l).eventually_le_const o).mono fun m o k a q cv e => by
  have deg i : (𝕐.all.cen (𝔸 k).h (S.x k i)).1 ∈ 𝕐.all.deg H (𝔸 k).h := Tests.Filtration.of_mem ..
  have row (U : Finset (Fin (d + 1))) : Cvx (a + #U • (𝔸 k).h).1 := Limit.Divisors.add_mem q (Products.Rough.convex_nsmul cv _)
  have new := kos_add (M := (S.sub O Y m).mod (S.sub O X m)) (a := a) deg
  have old := kos_add (M := (F.parts p Y m).mod (F.parts p X m)) (a := g k) deg
  have rank := (((S.onto O m).same (X := S.lower O X m) (Y := S.lower O Y m)).rank row row (coef_mem deg)).trans
    (((S.copies O m).same.rank row row (coef_mem deg)).trans (rank_shift S.cv row row (coef_mem deg)))
  have shift : (fun U : Finset (Fin (d + 1)) => a + #U • (𝔸 k).h + S.o) = (g k + #· • (𝔸 k).h) := funext fun _ => by rw [add_right_comm, e]
  replace rank := rank.trans (congrArg (fun b : Finset (Fin (d + 1)) → Deg H => Rk (Generic.matrix ((F.parts p Y m).mod (F.parts p X m)) b b fun U T =>
    (RamanujanBound.Koszul.coef (𝕐.all.cen (𝔸 k).h <| S.x k ·) T U).1).range ⊥) shift)
  have size {K : Type} [OpField K] {V : RamanujanBound.GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} (X Y : Generic.Part V) a : Rk (⊤ : Submodule Kᵐᵒᵖ ((Y.mod X).obj a)) ⊥ = Rk (Y.row a) (X.row a) :=
    (Rk.top_bot_subtype _).trans ((Rk.map_left ..).trans (congrArg (Rk _) (Submodule.ker_mkQ _)))
  simp only [size] at old new
  rw [sum_congr rfl fun U _ => (S.Rk_sub O X Y m (row U)).trans (congrArg (fun a => Rk ((F.parts p Y m).row a) ((F.parts p X m).row a)) (congrFun shift U))] at new
  have fin := ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun U _ => (Q.cone h c m).ne_top (F.isConvex (U, k)) _ _) (le_add_self.trans old.le)
  obtain ⟨z, small, key⟩ := exists_homology (F.on h c m (blocks.koszul g (𝔸 · |>.h) S.x S.mem)) (proj X m) (proj Y m)
  have := Rk_koszul_le 𝔸 (V := Q.module h c m) (g := g) (F.parts p X m) (F.parts p Y m) (F.equiv h c m) (kept x (proj_spec X m).1 (proj_spec X m).2).mem_iff
    (kept y (proj_spec Y m).1 (proj_spec Y m).2).mem_iff (proj_spec Y m).1 (dvd_of_le (proj_spec Y m).1 (by simpa only [proj_spec] using l m)) (equiv_koszul S.mem S.val) (key od) k
  rw [(proj_spec X m).2, (proj_spec Y m).2] at small
  refine ((ENNReal.add_left_inj fin).1 ((congrArg (_ + 2 * ·) rank.symm).trans (new.trans old.symm))).trans_le (le_of_eq_of_le ?_ (this.trans (ENNReal.ofReal_le_ofReal (small.trans o))))
  refine congrArg (fun D : Module.End _ _ => Rk D.ker D.range) (a₂ := (𝔸 k).koszul ((F.parts p Y m).mod (F.parts p X m)) (g k + #· • (𝔸 k).h))
    (LinearMap.ext fun v => funext fun T => (Products.Whole.diff_apply ..).trans (.trans ?_ (Window.koszul_apply (𝔸 k) ((F.parts p Y m).mod (F.parts p X m)) (g k + #· • (𝔸 k).h) v T).symm))
  simp only [show ∀ i, (𝔸 k).x i = 𝕐.all.cen (𝔸 k).h (S.x k i) from fun i => (Tests.Filtration.of_value ((𝔸 k).mem i)).symm.trans (congrArg _ (S.val k i))]

end FormsAsCovers.Summit.Prime.Inner.Folding.Term
