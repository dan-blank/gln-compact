import ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.BanachRingSums
import ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.AnalyticFunctions
import ArtinConjecture.SolubleLayers.PadicPeriods.PolydiscSeries

open Filter Topology
set_option linter.unusedSectionVars false

namespace ArtinSoluble.P.Phase.Val
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C]
  [CompleteSpace C] {B : Boundary p C} {σ : Type} [Fintype σ]

variable (B) in
structure Gens where
  s : Finset C
  int : ∀ c ∈ s, B.j.IsIntegralElem c

namespace Gens
variable (S : Gens B)

def O : Subring C := Subring.closure (Set.range B.j ∪ S.s)

theorem mem_O {x : C} (h : x ∈ S.O) : algebraMap C B.F x ∈ B.O S.s := by
  refine (Subring.closure_le (t := (B.O S.s).comap (algebraMap C B.F))).2 ?_ h
  rintro y (⟨y, rfl⟩ | h)
  · exact Subring.subset_closure (R := B.F) (.inl ⟨_, B.witt_map_eq_algebraMap y⟩)
  · exact Subring.subset_closure (R := B.F) (.inr ⟨y, h, rfl⟩)

theorem norm_le (x : S.O) : ‖(x : C)‖ ≤ 1 := by simpa using B.norm_O S.int (S.mem_O x.2)

theorem bdd (a : MvPowerSeries σ S.O) : Bdd (a.map S.O.subtype) := ⟨1, fun _ => S.norm_le _⟩

theorem _root_.ArtinSoluble.P.Phase.Val.ev_one (χ : Chars p σ) : ev (1 : MvPowerSeries σ C) χ = 1 := by
  simpa [Disc.mon] using Disc.ev_monomial 0 (1 : C) χ

def at' (χ : Chars p σ) : MvPowerSeries σ S.O →+* C where
  toFun a := ev (a.map S.O.subtype) χ
  map_zero' := by simp [Disc.ev_eq]
  map_one' := by rw [map_one, Val.ev_one]
  map_add' a b := by rw [map_add, Disc.add_ev (S.bdd a) (S.bdd b)]
  map_mul' a b := by rw [map_mul, Disc.mul_ev (S.bdd a) (S.bdd b)]

@[simp] theorem at_C (χ : Chars p σ) (c : S.O) : S.at' χ (.C c) = c := by
  simpa [Disc.mon, at'] using Disc.ev_monomial 0 (c : C) χ

variable (σ) in
def I : Ideal (MvPowerSeries σ S.O) where
  carrier := {a | ‖((a.constantCoeff : S.O) : C)‖ ≤ (p : ℝ)⁻¹}
  zero_mem' := by simp
  add_mem' a b := norm_add_le_of_le_ultrametric₄ (V := C) a b
  smul_mem' c a h := by
    change ‖(((c * a).constantCoeff : S.O) : C)‖ ≤ _
    rw [map_mul]; exact nmul (S.norm_le _) h

variable (B) in
def _root_.ArtinSoluble.P.Phase.Val.Rb (m : ℕ) : Subring B.F := Subring.closure {y | B.Bounded m {y}}

structure Rep (a : MvPowerSeries σ B.F) (u : Chars p σ × ℕ → C) : Prop where
  int : ∀ μ, a.coeff μ ∈ B.O S.s
  coeff : ∀ μ, ∀ᶠ m in atTop, a.coeff μ ∈ Rb B m
  val : ∀ χ, ∀ᶠ n in atTop, ev a χ ∈ Rb B n ∧ (ev a χ, u (χ, n)) ∈ B.graph n

variable {S} in
theorem Rep.bdd {a : MvPowerSeries σ B.F} {u} (h : S.Rep a u) : Bdd a := ⟨1, fun μ => B.norm_O S.int (h.int μ)⟩

open Classical in
variable (σ) in
def pairs : Subring (MvPowerSeries σ B.F × (Chars p σ × ℕ → C)) where
  carrier := {x | S.Rep x.1 x.2}
  zero_mem' := ⟨by simp, by simp, by simp [Disc.ev_eq, Prod.mk_zero_zero]⟩
  one_mem' := ⟨by simp [MvPowerSeries.coeff_one, ite_mem], by simp [MvPowerSeries.coeff_one, ite_mem], by simp [Val.ev_one, Prod.mk_one_one]⟩
  neg_mem' {x} h := ⟨fun μ => neg_mem (h.int μ), fun μ => (h.coeff μ).mono fun _ => neg_mem, fun χ => (h.val χ).mono fun n h => by
    rw [show ev (-x).1 χ = -ev x.1 χ by simp [Disc.ev_eq, tsum_neg]]; exact ⟨neg_mem h.1, neg_mem h.2⟩⟩
  add_mem' h k := ⟨fun μ => add_mem (h.int μ) (k.int μ), fun μ => ((h.coeff μ).and (k.coeff μ)).mono fun _ h => add_mem h.1 h.2,
    fun χ => ((h.val χ).and (k.val χ)).mono fun n e => by
      rw [Prod.fst_add, Disc.add_ev h.bdd k.bdd]; exact ⟨add_mem e.1.1 e.2.1, add_mem e.1.2 e.2.2⟩⟩
  mul_mem' h k := by
    refine ⟨fun μ => ?_, fun μ => ?_, fun χ => ((h.val χ).and (k.val χ)).mono fun n e => ?_⟩ <;> rw [Prod.fst_mul]
    · rw [MvPowerSeries.coeff_mul]; exact sum_mem fun _ _ => mul_mem (h.int _) (k.int _)
    · rw [MvPowerSeries.coeff_mul]
      filter_upwards [(eventually_all_finset (Finset.HasAntidiagonal.antidiagonal μ)).2 fun x _ => (h.coeff x.1).and (k.coeff x.2)] with m H
      exact sum_mem fun x hx => mul_mem (H x hx).1 (H x hx).2
    · rw [Disc.mul_ev h.bdd k.bdd]; exact ⟨mul_mem e.1.1 e.2.1, mul_mem e.1.2 e.2.2⟩

def Fam {α : Type} (u : α → Chars p σ × ℕ → C) : Prop :=
  ∃ a : α → MvPowerSeries σ B.F, (∀ i, S.Rep (a i) (u i)) ∧ (∀ μ, ∀ᶠ m in atTop, B.Null m fun i => (a i).coeff μ) ∧
    ∀ χ : Chars p σ, ∀ᶠ m in atTop, B.Null m (fun i => ev (a i) χ) ∧ ∀ i, (ev (a i) χ, u i (χ, m)) ∈ B.graph m

variable {S} in
theorem Fam.sum {α ι : Type} [Fintype ι] (c : ι → S.pairs σ) {u : ι → α → Chars p σ × ℕ → C} (h : ∀ i, S.Fam (u i)) :
    S.Fam fun a => ∑ i, (c i).1.2 * u i a := by
  classical
  choose x h1 h2 h3 using h
  refine ⟨fun a => ∑ i, (c i).1.1 * x i a, fun a => ?_, fun μ => ?_, fun χ => ?_⟩
  · have : S.Rep _ _ := (S.pairs σ).sum_mem (t := .univ) fun i _ => mul_mem (c i).2 (show (x i a, u i a) ∈ S.pairs σ from h1 i a)
    simpa [Prod.fst_sum, Prod.snd_sum] using this
  · filter_upwards [(eventually_all_finset (Finset.univ ×ˢ Finset.HasAntidiagonal.antidiagonal μ)).2 fun e _ => ((c e.1).2.coeff e.2.1).and (h2 e.1 e.2.2)] with m H
    simpa only [map_sum, MvPowerSeries.coeff_mul, Finset.sum_product] using B.null_sum _ _ _ (fun e h => (H e h).1) fun e h => (H e h).2
  · filter_upwards [eventually_all.2 fun i => ((c i).2.val χ).and (h3 i χ)] with m H
    have b (a i) : Bdd ((c i).1.1 * x i a) := Rep.bdd ((S.pairs σ).mul_mem (c i).2 (show (x i a, u i a) ∈ S.pairs σ from h1 i a))
    simp only [Disc.ev_sum _ (b _), Disc.mul_ev (Rep.bdd (c _).2) (h1 _ _).bdd]
    refine ⟨B.null_sum _ _ _ (fun i _ => (H i).1.1) fun i _ => (H i).2.1, fun a => ?_⟩
    rw [Finset.sum_apply, prod_mk_sum]
    exact sum_mem fun i _ => mul_mem (H i).1.2 ((H i).2.2 a)

end Gens
end
end ArtinSoluble.P.Phase.Val
