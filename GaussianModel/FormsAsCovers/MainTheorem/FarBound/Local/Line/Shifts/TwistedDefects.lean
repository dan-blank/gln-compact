import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Shifts.Main
import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Value.ApproximateRegularity

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Grand.GradedComplexes Transport Filter Topology Finset Tests.Filtration Tests.Sec Robustness.Hodge GenericFibreTheory.Rational
open Summit.Model.Over hiding IsOver loss thin ground
open RamanujanBound (Axes GrMod BigLength Koszul.coef)
open Transport.Frame (rowModuleFunctor)
open Robustness.Ranks (koszulHomologyLength₃ koszulHomologyLength_nonneg₂)
open FormsAsCovers.Sheaf (kos kos_apply KoszulIndex)
open scoped ENNReal

section
variable {G B S G' B' S' α β : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike S' B'] [AddSubgroupClass S' B'] {𝒜' : G' → S'} [GradedRing 𝒜'] {r : ℕ} {𝔸 𝔸₁ 𝔸₂ : Axes 𝒜 r}
  {R : Type} [Ring R] [BigLength R] (M : GrMod 𝒜 (Spaces R)) {a : G} {η : ℝ} [Fintype α]

variable {M}

theorem commute_rees {A : Type} [Ring A] {T : G → AddSubgroup A} [SetLike.GradedMonoid T] {x} (o : x ∈ Rees.deg T a) (comm : ∀ m, ∀ a ∈ T m, Commute (Rees.val T x) a) (b) :
    Commute x b := by
  induction b using DirectSum.Decomposition.inductionOn (Rees.deg T) with
  | zero => simp
  | @homogeneous m b => exact Rees.ext (SetLike.mul_mem_graded o b.2) (add_comm m a ▸ SetLike.mul_mem_graded b.2 o) (by simpa using! comm m _ (Rees.val_mem b.2))
  | add _ _ a b => exact a.add_right b

end

variable {P P' ι R : Type} [Divisors P] [Divisors P'] [Fintype ι] [DecidableEq ι] [Ring R] [BigLength R] {d d' : ℕ} {X : Summit.Model P d} {X' : Summit.Model P' d'}

theorem exists_toric_params {g : P → ℝ} {Q} (near : X.Near g Q) : ∃ (s : ∀ n, Finset (X.E n)) (c : Fin (d + 1) → Coefficients X),
    (∀ n, ∀ φ ∈ s n, ∀ G : Val _, G φ ≤ Q n G) ∧ ∀ Y : X.Over, ∃ y : ∀ n, Fin (d + 1) → Cen (Y.variety n), (∀ n, IsParams _ (Q n) (y n)) ∧
      ∀ i, (fun n => (y n i).1) = toric Y s (c i) := by
  choose s le ge using fun n => isPolytope_iff.1 (near.2 n)
  replace ge n (G : Val _) : ∃ φ ∈ s n, Q n G ≤ G φ := (ge n G).imp fun _ h => ⟨h.1, by simp [h.2]⟩
  choose x h m using fun n => Summit.Model.exists_plain_params (X.chart n).variety (near.2 n) (le n) (ge n)
  have this (i : Fin (d + 1)) (n : ℕ) : ∃ c : X.E n → ℕ → X.k, (x n i).1 = ∑ φ ∈ s n, (X.chart n).variety.unit φ * emb _ _ (UltraPower.mk late (c φ)) := by
    obtain ⟨f, e⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' _).1 (m n i)
    choose c k using fun φ => (UltraPower.mk_surjective late).exists.1 (f φ).2
    exact ⟨c, by rw [← e, AddSubmonoidClass.coe_finsetSum]; exact sum_congr rfl fun φ _ => ((X.chart n).variety.commute_unit φ _).symm.trans (congrArg _ (k φ).symm)⟩
  choose c e using this
  refine ⟨s, c, le, fun Y => ?_⟩
  let f := UltraPower.map late Y.change.hom
  have fix : ∀ n i (g : 𝔖), g • (x n i).1 = (x n i).1 := fun n i g =>
    congrFun (X.self.hasSwaps.fix g ⟨fun _ => (x n i).1, Subring.mem_center_iff.2 fun z => funext fun k => Subring.mem_center_iff.1 (x n i).2 (z k)⟩) 0
  have cen : ∀ n i, f (x n i).1 ∈ Subring.center _ := fun n i => Subring.mem_center_iff.2 fun _ =>
    (Apart.commute (.of_fixed fun g => (map_smul f g _).symm.trans (congrArg f (fix n i g)))).symm
  have mem {n D z} (m : z ∈ (X.chart n).variety.𝒜 D) : f z ∈ (Y.variety n).𝒜 D := ((X.chart n).change Y.change).mem (X.chart n).axioms m
  refine ⟨fun n i => ⟨_, cen n i⟩, fun n => Cover.Model.isParams_of_reaches (φ := ((↑) : s n → _)) (near.2 n) (fun i => mem ((h n).mem i)) (fun φ => le n φ φ.2)
    (fun G => let ⟨φ, m, e⟩ := ge n G; ⟨⟨φ, m⟩, e⟩) fun φ => ?_, fun i => funext fun n => ?_⟩
  · obtain ⟨b, m, e⟩ := Cover.Model.reaches (h n) (le n φ φ.2)
    exact ⟨(f <| b ·), (mem <| m ·), ((map_sum f ..).trans (sum_congr rfl fun _ _ => map_mul ..)).symm.trans ((congrArg f e).trans (UltraPower.map_mk ..))⟩
  · refine (congrArg f (e i n)).trans ((map_sum ..).trans (sum_congr rfl fun φ _ => (map_mul ..).trans (congrArg₂ _ (UltraPower.map_mk ..) ?_)))
    simp only [f, emb_mk, UltraPower.map_mk, Function.comp_def, Y.change.const]

theorem exists_section_eventually_eq {Y : X.Over} {n Q s} (q : IsPolytope Q) (h : s ∈ (Y.variety n).𝒜 Q) : ∃ t ∈ Y.all.sec (Q ∘ X.val n), ∀ᶠ m in late, t m = s := by
  have (m : ℕ) : ∃ R t, IsPolytope R ∧ t ∈ (Y.variety m).𝒜 R ∧ (n ≤ m → R ∘ X.val m = Q ∘ X.val n ∧ t = s) := by
    by_cases l : n ≤ m
    · obtain ⟨f, k, e⟩ := X.mono l
      have k : ((X.chart n).map Y.change).Maps ((X.chart m).map Y.change) id f := Chart.Maps.map (c := .id ..) k Y.change
      exact ⟨_, s, q.comp f, k.mem h, fun _ => ⟨funext fun p => congrArg Q (e p), rfl⟩⟩
    · exact ⟨_, 0, .zero, zero_mem _, fun h => (l h).elim⟩
  choose R t r k e using this
  have l := (eventually_ge_atTop n).filter_mono Nat.hyperfilter_le_atTop
  exact ⟨t, (Tests.Tower.mem_sec (T := Y.tower) (show X.Near _ R from .of_eq r (l.mono fun m l => (e m l).1))).2 (.of_mem k), l.mono fun m l => (e m l).2⟩

theorem mem_wide_of_terms {Y : X.Over} {D Q} (q : X.Near D Q) {z : Y.flat.Ring} (h : ∀ n, UltraPower.diag late (z n) ∈ Y.wideSec (Q n ∘ X.val n)) : Y.flat.fn z ∈ Y.wideSec D := by
  choose a e using fun n => mk₂_surjective (z n)
  refine .inr ⟨D, q.1, le_rfl, fun q => a q.1 q.2, congrArg Y.flat.fn (funext e), fun V v => eventually_threefoldUltrafilter.2 ((eventually_mem_near q v).mono fun n v => ?_)⟩
  obtain ⟨b, f, t⟩ := (mem_wideSec (X.isConvex (q.2 n))).1 (h n)
  exact (eventually_threefoldUltrafilter.1 (nearby_congr (b := fun q : ℕ × ℕ × ℕ => a n q.2) t (mk₃_eq_iff.1 (f.trans (congrArg (UltraPower.diag late) (e n).symm))) v)).exists.choose_spec

namespace Moving
variable {f : Product ι X X'} {Y : X'.Over} {Z : Shifts Y.C (ι → ℚ)} (M : Moving (Y := f.hom.under Y) f Z (f.powerOn Y .univ)) {H : (Summit.convex P').Convex}

abbrev twisted (W : WideMod Y H R) : GrMod (X'.self.all.deg H) (Spaces R) := Map.res ⟨.id _, M.ring, M.mem_all⟩ W

def sums {n} (Q : Val (X'.E n) → ℝ) (m : ℤ) : AddSubgroup (UltraPower Y.flat.F late) :=
  .closure {z | ∃ k : ℕ, k = m ∧ ∃ s ∈ (X'.self.variety n).𝒜 (k • Q), ∃ w, ultraMap M.ψ M.norm s * UltraPower.diag late (slides Y.Fn Z w) = z}

theorem commute_slides (s : UltraPower X'.F late) (w) : Commute (ultraMap M.ψ M.norm s) (UltraPower.diag late (slides Y.Fn Z w)) := by
  obtain ⟨s, rfl⟩ := UltraPower.mk_surjective late s
  rw [ultraMap_mk, show slides Y.Fn Z w = M.ψ (f.x w) * spread Y.Fn Z fun _ => f.powerOn Y .univ (-w) by
    rw [M.new, mul_assoc, ← map_mul]; simp [Pi.mul_def, ← AddChar.map_add_eq_mul, ← Pi.one_def], spread_const]
  exact Commute.map (.pi fun k => ((f.commute ..).symm.map M.ψ).mul_right (Apart.commute (.of_fixed fun g =>
    (map_smul (UltraPower.diag late) g _).symm.trans (congrArg _ (smul_central ..)))).symm) (UltraPower.mk late)

variable {n : ℕ} {Q : Val (X'.E n) → ℝ}

theorem mul_mem_sums {i j a b} (p : a ∈ M.sums Q i) (q : b ∈ M.sums Q j) : a * b ∈ M.sums Q (i + j) := by
  refine (AddSubgroup.closure_le ((M.sums Q _).comap (.mulRight b))).2 ?_ p
  rintro _ ⟨i, rfl, s, m, v, rfl⟩
  refine (AddSubgroup.closure_le ((M.sums Q _).comap (.mulLeft _))).2 ?_ q
  rintro _ ⟨j, rfl, t, k, w, rfl⟩
  exact AddSubgroup.subset_closure ⟨i + j, rfl, _, add_smul i j Q ▸ (X'.self.variety n).mul_mem m k, v + w, by
    rw [AddChar.map_add_eq_mul, map_mul, map_mul]; exact (M.commute_slides ..).mul_mul_mul_comm ..⟩

theorem exists_sum {x} (h : IsParams (X'.self.variety n) Q x) {a} (m : a ∈ M.sums Q (d' + 1)) :
    ∃ b : _ → _, (∀ j, b j ∈ M.sums Q d') ∧ ∑ j, b j * ultraMap M.ψ M.norm (x j).1 = a := by
  induction m using AddSubgroup.closure_induction with
  | mem _ m =>
    obtain ⟨k, e, s, m, w, rfl⟩ := m
    obtain rfl : k = d' + 1 := by omega
    obtain ⟨b, o, e⟩ := (X'.self.variety n).exists_solution (g := fun (_ : Unit) i => x i) (a := fun _ => s) (D := fun _ => d' • Q) <| .of_forall fun j ξ k =>
      (h.onto ((X'.self.variety n).isPolytope_narrow j) (add_comm ((d' + 1) • Q) _ ▸ m _ ξ k)).imp fun _ h => ⟨add_comm (d' • Q) _ ▸ h.1, fun _ => h.2⟩
    refine ⟨_, fun j => AddSubgroup.subset_closure ⟨d', rfl, _, o j, w, rfl⟩, ?_⟩
    rw [← e (), map_sum, sum_mul]
    exact sum_congr rfl fun j _ => by rw [← Subring.mem_center_iff.1 (x j).2, map_mul]; exact (M.commute_slides ..).symm.right_comm _
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ p q => obtain ⟨⟨a, u, rfl⟩, b, v, rfl⟩ := And.intro p q; exact ⟨a + b, fun j => add_mem (u j) (v j), by simp [add_mul, sum_add_distrib]⟩
  | neg _ _ p => obtain ⟨a, p, rfl⟩ := p; exact ⟨-a, by simpa⟩

theorem sums_mem {D Q} (q : X'.Near D Q) {m} {z : Y.flat.Ring} (h : ∀ n, z n ∈ M.sums (Q n) m) : Y.flat.fn z ∈ Y.wideSec (m • D) := by
  obtain k | k := m
  · rw [Int.ofNat_eq_natCast, natCast_zsmul]
    replace q : X'.Near (k • D) (k • Q) := Tests.Tower.near_nsmul (T := Y.tower) q k
    refine mem_wide_of_terms q fun n => (AddSubgroup.closure_le ((Y.wideSec ((k • Q) n ∘ X'.val n)).comap
      (UltraPower.diag (F := UltraPower Y.flat.F late) late).toRingHom.toAddMonoidHom)).2 ?_ (h n)
    rintro _ ⟨_, ⟨⟩, s, m, w, rfl⟩
    obtain ⟨t, m, e⟩ := exists_section_eventually_eq (q.2 n) m
    have := mul_mem_wideSec (M.mem_all m) (const_mem_wide (Y := Y) (mk₂ fun _ => od (Z.op w)))
    rw [add_zero, emb_mk₂, map_oddEmbedding, show M.ring t = UltraPower.diag late (ultraMap M.ψ M.norm s) from
      UltraPower.mk_congr late (e.mono fun _ => congrArg (ultraMap M.ψ M.norm))] at this
    exact AddSubgroup.mem_comap.2 (show UltraPower.diag late (_ * _) ∈ _ by rwa [map_mul])
  · rw [show z = 0 from funext fun n => by simpa [sums] using h n, map_zero]; exact zero_mem _

theorem commute_sums {z m a} (c : z ∈ Subring.center (UltraPower X'.F late)) (k : a ∈ M.sums Q m) : Commute (ultraMap M.ψ M.norm z) a := AddSubgroup.closure_induction
  (by rintro _ ⟨-, -, s, -, w, rfl⟩; exact (Commute.map (Subring.mem_center_iff.1 c s).symm _).mul_right (M.commute_slides ..)) (by simp) (fun _ _ _ _ => .add_right)
  (fun _ _ => .neg_right) k

theorem exists_charts {D} (cv : IsConvex D) : ∃ (Q : _) (x : ∀ n, Fin (d' + 1) → Cen (X'.self.variety n)) (x' y' : _), X'.Near D Q ∧ (∀ n, IsParams _ (Q n) (x n)) ∧
    X'.self.all.IsChart D x' ∧ (∀ j, (x' j).1 = fun n => (x n j).1) ∧ Y.flat.all.IsChart D y' ∧ ∀ j n, (y' j).1 n ∈ M.sums (Q n) 1 := by
  obtain ⟨Q, near⟩ := X'.exists_near cv
  obtain ⟨s, u, le, all⟩ := exists_toric_params near
  obtain ⟨⟨x, p, a⟩, y, q, b⟩ := And.intro (all X'.self) (all Y.flat)
  obtain ⟨x', first, ex⟩ : ∃ z, X'.self.all.IsChart D z ∧ ∀ j, (z j).1 = fun n => (x n j).1 := ⟨_, ⟨Q, x, near, p, rfl⟩, fun _ => rfl⟩
  obtain ⟨y', second, ey⟩ : ∃ z, Y.flat.all.IsChart D z ∧ ∀ j, (z j).1 = toric Y.flat s (u j) := ⟨_, ⟨Q, y, near, q, rfl⟩, b⟩
  refine ⟨Q, x, x', y', near, p, first, ex, second, fun j n => ?_⟩
  have k φ (m : φ ∈ s n) : ultraMap M.ψ M.norm ((X'.self.variety n).unit φ * emb _ _ (UltraPower.mk late (u j n φ))) *
      UltraPower.diag late (slides Y.Fn Z (-(f.weight n · φ))) ∈ M.sums (Q n) 1 := AddSubgroup.subset_closure ⟨1, rfl, _, (X'.self.variety n).𝒜_mono (by simp)
    ((X'.self.variety n).mul_mem ((X'.self.variety n).unit_mem (le n φ m)) ((X'.self.variety n).const_mem _)), _, rfl⟩
  refine Set.mem_of_eq_of_mem (.symm ?_) ((M.sums (Q n) 1).sum_mem k)
  obtain ⟨g, copy⟩ := exists_copy TestsBoundedBy.even (Set.countable_singleton ((y' j).1 n))
  refine .trans (b := ev ((y' j).1 n)) ?_ ((copy _ rfl).trans (congrFun (Y.flat.hasSwaps.fix g (y' j)) n))
  simp only [ey, toric_eq, ← sum_fn, map_sum]
  refine sum_congr rfl fun φ _ => ?_
  rw [map_mul, (M.commute_slides ..).right_comm, emb_mk, show (X'.self.variety n).unit φ = UltraPower.mk late fun _ => (X'.chart n).x φ from rfl, ultraMap_mk, ultraMap_mk, ev_mk]
  refine (map_mul (UltraPower.mk late) .. |>.trans (congrArg (· * _) (map_mul ..))).symm.trans (congrArg _ (funext fun k => show M.ψ _ * slides _ Z _ * M.ψ _ = _ from ?_))
  obtain ⟨a, e⟩ := f.const (u j n φ k)
  rw [map_mul ev, ← Y.flat.change.const]; beta_reduce
  rw [← e, ← f.hom.change.const, M.old, f.scalar, f.commute, map_mul, map_mul, map_mul, M.old, M.new, ← spread_shift Z _ fun _ => _, mul_assoc (ev _), mul_assoc (spread _ Z _),
    ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, mul_one, spread_const, ← ev_central, map_ev]
  simp only [Product.powerOn, mem_univ, ite_true]; rfl

end Moving
end FormsAsCovers.Summit.Far.Line
