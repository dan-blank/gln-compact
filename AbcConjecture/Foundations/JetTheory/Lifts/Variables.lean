module

public import AbcConjecture.Foundations.JetTheory.Lifts.PrimeCounting
public import AbcConjecture.Foundations.JetTheory.Variables
import AbcConjecture.Foundations.JetTheory.Lifts.Variables.TwoDigits

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone

variable {Γ Δ : Type}

def iv {q : ℕ} (X : NameSampleSpace → ZMod q) : NameSampleSpace → ℤ := fun ω => ((X ω).val : ℤ)
def rs (m : ℕ) (V : NameSampleSpace → ℤ) : NameSampleSpace → ZMod m := fun ω => (V ω : ZMod m)
def sh {q : ℕ} (X : NameSampleSpace → ZMod q) (V : NameSampleSpace → ℤ) : NameSampleSpace → ZMod q := fun ω => X ω + (V ω : ZMod q)
def Hat (s : Sc) {m : ℕ} [NeZero m] (E : NameSampleSpace → ZMod m) (V : NameSampleSpace → ℤ) : Prop :=
  Unif E ∧ pr (fun ω => E ω ≠ rs m V ω) ≤ s.J⁻¹ ^ 4
instance instFactPrimeValNat_abcConjecture (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩
instance instNeZeroNatValPrime (p : Nat.Primes) : NeZero (p : ℕ) := ⟨p.2.ne_zero⟩
def Fit (s : Sc) (n C₀ : ℕ) (V : NameSampleSpace → ℤ) : Prop := Loc V ∧ ∀ p : PrimeWindow₂ C₀ s.J,
  ∃ E : NameSampleSpace → ZMod ((p.1 : ℕ) ^ n), Unif E ∧ pr (fun ω => E ω ≠ rs _ V ω) ≤ 2 * s.J⁻¹ ^ 5
open Classical in
def HasSize (J z : ℝ) (L : NameSampleSpace → ℤ) : Prop :=
  ∃ I, Var.IsVariableOn (Setoid.ker L) I ∧ ∀ A : Set ℤ, |nameCountingProb I (fun ω => L ω ∈ A) -
    (((Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).filter (· ∈ A)).card : ℝ) / (2 * ⌊Real.exp z⌋ + 1)| ≤ J⁻¹ ^ 5
def sized (z : ℝ) (l : ℕ) : NameSampleSpace → ℤ := fun ω => iv (coord (2 * ⌊Real.exp z⌋₊ + 1) l) ω - ⌊Real.exp z⌋₊
def sizedName (z : ℝ) (l : ℕ) : Name := nm (2 * ⌊Real.exp z⌋₊ + 1) l

structure Box (q q' : ℕ) where
  lX : ℕ
  lY : ℕ
  ne : nm q lX ≠ nm q' lY
  g : ℕ → Ren
  g_add : ∀ v v', g (v + v') = g v * g v'
  ren : ∀ v, Renaming (g v).1 {nm q lX, nm q' lY}
  gX : ∀ v : ℕ, variableMap₂ (g v) (coord q lX) = sh (coord q lX) fun ω => v * iv (coord q' lY) ω
  shiftCoordSnd : ∀ v, variableMap₂ (g v) (coord q' lY) = coord q' lY
namespace Box
variable {q q' : ℕ} (B : Box q q')
abbrev X : NameSampleSpace → ZMod q := coord q B.lX
abbrev Y : NameSampleSpace → ZMod q' := coord q' B.lY
abbrev I : Finset Name := {nm q B.lX, nm q' B.lY}
theorem unif [NeZero q] [NeZero q'] (h : 2 ≤ q) (h' : 2 ≤ q') : Unif (pair B.X B.Y) :=
  unif_pair_iff.2 ⟨Vars.unif_coord_one h _, Vars.unif_coord_one h' _, Vars.indep_coord B.ne⟩
theorem funOf_coordinateRestriction₃ (h : 2 ≤ q) (h' : 2 ≤ q') : FunOf (pair B.X B.Y) (CoordinateRestriction₂ B.I) ∧ FunOf (CoordinateRestriction₂ B.I) (pair B.X B.Y) := by
  have : NeZero q := ⟨by omega⟩
  have : NeZero q' := ⟨by omega⟩
  refine ⟨fun ω ω' e => Prod.ext ?_ ?_, fun ω ω' e => funext fun ⟨n, hn⟩ => ?_⟩
  · exact congrArg (Vars.letter h _) (congrFun e ⟨nm q B.lX, by simp⟩)
  · exact congrArg (Vars.letter h' _) (congrFun e ⟨nm q' B.lY, by simp⟩)
  · rcases Finset.mem_insert.1 hn with rfl | hn
    · exact (Vars.letter h _).injective (congrArg Prod.fst e)
    · obtain rfl := Finset.mem_singleton.1 hn
      exact (Vars.letter h' _).injective (congrArg Prod.snd e)
end Box
set_option linter.unusedVariables false in
theorem exists_box {q q' : ℕ} (h : 2 ≤ q) (h' : 2 ≤ q') {lX lY : ℕ} (ne : nm q lX ≠ nm q' lY) :
    ∃ B : Box q q', B.lX = lX ∧ B.lY = lY :=
  have : NeZero q := ⟨by omega⟩
  ⟨⟨lX, lY, ne, fun v => Vars.shiftRenaming h ne v, fun v v' => by rw [Nat.cast_add, Vars.shiftRenaming_add],
    fun v => Vars.shiftPerm_renaming h ne v, fun v => Vars.renameVar_shiftRenaming_left h ne v,
    fun v => Vars.renameVar_shiftRenaming_right h ne v⟩, rfl, rfl⟩
theorem exists_name_notMem (q : ℕ) (I : Finset Name) : ∃ l, nm q l ∉ I := by
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (I.image Prod.snd)
  exact ⟨l, fun h => hl (Finset.mem_image_of_mem Prod.snd h)⟩
theorem dependsOn_coord (q l : ℕ) : DependsOn (coord q l) (({nm q l} : Finset Name) : Set Name) :=
  Vars.dependsOn_coord q l
theorem exists_move_coord (q l : ℕ) (I : Finset Name) :
    ∃ (g : Ren) (l' : ℕ), nm q l' ∉ I ∧ variableMap₂ g (coord q l) = coord q l' := by
  obtain ⟨g, I', hd, τ, hg, -, hI, -⟩ := exists_exchange_disjoint {nm q l} I
  refine ⟨g, τ (q - 2) l, fun h => Finset.disjoint_left.1 hd ?_ (Finset.mem_union_right _ h), ?_⟩
  · exact hI ▸ Finset.mem_image_of_mem (nameMap τ) (Finset.mem_singleton_self (nm q l))
  · rw [variableMap₂, hg]
    rfl

theorem hat_fresh [Fintype Γ] {Z : NameSampleSpace → Δ} {V E₀ : NameSampleSpace → Γ} (hV : Loc V) (h₀ : Unif E₀) (hi : Indep E₀ Z)
    (I : Finset Name) : ∃ (E : NameSampleSpace → Γ) (U : Finset Name), Disjoint I U ∧ Unif E ∧ Indep E Z ∧
      pr (fun ω => E ω ≠ V ω) ≤ pr (fun ω => E₀ ω ≠ V ω) ∧ FunOf E (pair (pair Z V) (CoordinateRestriction₂ U)) :=
  Vars.hat_fresh hV h₀ hi I
theorem Hat.variableMap₆ {s : Sc} {m : ℕ} [NeZero m] {E : NameSampleSpace → ZMod m} {V : NameSampleSpace → ℤ} (h : Hat s E V) (hV : Loc V) (g : Ren) :
    Hat s (variableMap₂ g E) (variableMap₂ g V) :=
  ⟨h.1.variableMap₃ g, (prob_renameVar g (Vars.loc₂ h.1.1 hV fun e v => e ≠ (v : ZMod m))).trans_le h.2⟩
theorem prob_wrap_le {q : ℕ} [NeZero q] {X : NameSampleSpace → ZMod q} {V : NameSampleSpace → ℤ} (hX : Unif X) (hi : Indep X V) {m : ℝ}
    (hm : ∀ ω, |(V ω : ℝ)| ≤ m) : pr (fun ω => iv (sh X V) ω ≠ iv X ω + V ω) ≤ m / q :=
  Vars.prob_wrap_le₂ hX hi hm
theorem exists_split {q m : ℕ} [NeZero q] [NeZero m] (hm : m ≤ q) {X : NameSampleSpace → ZMod q} {Z : NameSampleSpace → Δ} (hX : Unif X)
    (hi : Indep X Z) : ∃ (E : NameSampleSpace → ZMod m) (Q : NameSampleSpace → Fin (q / m)), Unif (pair E Q) ∧ Indep (pair E Q) Z ∧
      pr (fun ω => iv X ω ≠ iv E ω + m * (Q ω : ℕ)) ≤ m / q := by
  have : NeZero (q / m) := ⟨(Nat.div_pos hm (NeZero.pos m)).ne'⟩
  obtain ⟨E, K, hE, hEi, hτ⟩ := Vars.exists_digits (m := m) rfl hX hi
  exact ⟨E, fun ω => (Vars.finEquivZMod _).symm (K ω),
    hE.comp (balanced_equiv ((Equiv.refl _).prodCongr (Vars.finEquivZMod _).symm)),
    Vars.indep_left hEi fun _ _ e => congrArg (Prod.map id (Vars.finEquivZMod _).symm) e, hτ⟩
theorem HasSize.loc {J z : ℝ} {L : NameSampleSpace → ℤ} (h : HasSize J z L) : Loc L :=
  let ⟨I, hI, _⟩ := h
  ⟨I, dependsOn_iff_on.2 hI⟩
open Classical in
private theorem hasSize_iff {J z : ℝ} {L : NameSampleSpace → ℤ} : HasSize J z L ↔ Loc L ∧ ∀ A : Set ℤ, |pr (fun ω => L ω ∈ A) -
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0| ≤ J⁻¹ ^ 5 := by
  have box : ∀ A : Set ℤ, (𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0) =
      (((Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).filter (· ∈ A)).card : ℝ) / (2 * ⌊Real.exp z⌋ + 1) := fun A => by
    have c : (Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊).card = 2 * ⌊Real.exp z⌋₊ + 1 := by
      rw [Int.card_Icc]; omega
    rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, c, ← Int.natCast_floor_eq_floor (Real.exp_pos z).le]
    push_cast
    rfl
  have count : ∀ {I : Finset Name}, DependsOn L (I : Set Name) → ∀ A : Set ℤ,
      pr (fun ω => L ω ∈ A) = nameCountingProb I fun ω => L ω ∈ A := fun hI A => prob_eq_probOn fun _ _ e => by rw [hI e]
  simp only [box]
  exact ⟨fun ⟨I, hI, h⟩ => ⟨⟨I, dependsOn_iff_on.2 hI⟩, fun A => count (dependsOn_iff_on.2 hI) A ▸ h A⟩,
    fun ⟨⟨I, hI⟩, h⟩ => ⟨I, dependsOn_iff_on.1 hI, fun A => count hI A ▸ h A⟩⟩
private theorem two_le_size {z : ℝ} (hz : 0 ≤ z) : 2 ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
  have : 1 ≤ ⌊Real.exp z⌋₊ := Nat.le_floor (by simpa using hz)
  omega
open Classical in
private theorem prob_sized_mem {z : ℝ} (hz : 0 ≤ z) (l : ℕ) (A : Set ℤ) : pr (fun ω => sized z l ω ∈ A) =
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0 := by
  have hX := Vars.unif_coord_one (two_le_size hz) l
  refine (Vars.prob_eq_expect_ite hX fun x => (x.val : ℤ) + -⌊Real.exp z⌋₊ ∈ A).trans
    ((Vars.expect_val _ _ fun a => if a ∈ A then (1 : ℝ) else 0).trans (Finset.expect_congr ?_ fun _ _ => rfl))
  ext a
  rw [Finset.mem_Ico, Finset.mem_Icc]
  omega
private theorem loc_sized (z : ℝ) (l : ℕ) : Loc (sized z l) :=
  Loc.comp ⟨_, dependsOn_coord _ l⟩ fun x : ZMod (2 * ⌊Real.exp z⌋₊ + 1) => (x.val : ℤ) - ⌊Real.exp z⌋₊
theorem hasSize_sized {J z : ℝ} (hJ : 0 ≤ J) (hz : 0 ≤ z) (l : ℕ) : HasSize J z (sized z l) :=
  hasSize_iff.2 ⟨loc_sized z l, fun A => by rw [prob_sized_mem hz, sub_self, abs_zero]; positivity⟩
set_option linter.unusedVariables false in
theorem sized_le {z : ℝ} (hz : 0 ≤ z) (l : ℕ) (ω : NameSampleSpace) : |(sized z l ω : ℝ)| ≤ Real.exp z := by
  have hlt := ZMod.val_lt (coord (2 * ⌊Real.exp z⌋₊ + 1) l ω)
  have hb : |sized z l ω| ≤ ⌊Real.exp z⌋₊ := by
    rw [sized, iv, abs_le]
    omega
  exact le_trans (by exact_mod_cast hb) (Nat.floor_le (Real.exp_pos z).le)
theorem dependsOn_sized (z : ℝ) (l : ℕ) : DependsOn (sized z l) (({sizedName z l} : Finset Name) : Set Name) :=
  fun _ _ e => by simp only [sized, iv, dependsOn_coord _ l e]
theorem HasSize.conj {J z : ℝ} {L L' : NameSampleSpace → ℤ} (h : HasSize J z L) (h' : HasSize J z L') :
    ∃ g : Ren, pr (fun ω => variableMap₂ g L ω ≠ L' ω) ≤ 2 * J⁻¹ ^ 5 := by
  obtain ⟨I, hI, hI'⟩ := Vars.exists_common h.loc h'.loc
  obtain ⟨g, -, hg⟩ := conj_near hI hI' (ε := 2 * J⁻¹ ^ 5) fun A => by
    linarith [abs_sub_le_iff.1 ((hasSize_iff.1 h).2 A), abs_sub_le_iff.1 ((hasSize_iff.1 h').2 A)]
  exact ⟨g, hg⟩
def floorExpHalf (z : ℝ) : ℕ := ⌊Real.exp (z / 2)⌋₊
end AbcFoundations.JetTheory
