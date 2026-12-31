import GaussianModel.RankTwo.Foundations.ValuedFields.Metric

noncomputable section
namespace RankTwoForms.ValuedField
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ : Type} [Finite ι] [Finite κ] {J : Type*} {M N X Z : K.Mod ι} {Y : J → K.Mod ι} {P : Set (K.Mod ι)}
  {S : Set Site} {ε : ℝ}

structure TorsionPair (K : Lin) [Tensor K] [ValuedField K] (ι : Type) [Finite ι] where
  top : K.Mod ι
  bot : K.Mod ι
  le : bot ≤ top
  torsion : top ≲ bot := by within

namespace TorsionPair
variable {Q : TorsionPair K ι}

def Sub (Q : TorsionPair K ι) : Type := {Y : K.Mod ι // Q.bot ≤ Y ∧ Y ≤ Q.top}

instance : Lattice Q.Sub := Subtype.lattice (fun _ _ a b => ⟨le_sup_of_le_left a.1, sup_le a.2 b.2⟩) fun _ _ a b => ⟨le_inf a.1 b.1, inf_le_of_left_le a.2⟩

instance : BoundedOrder Q.Sub where
  top := ⟨_, Q.le, le_rfl⟩
  bot := ⟨_, le_rfl, Q.le⟩
  le_top a := a.2.2
  bot_le a := a.2.1

def Sub.val (a : Q.Sub) : K.Mod ι := a.1
def elt (Q : TorsionPair K ι) (Y : K.Mod ι) (h : Y ∈ Set.Icc Q.bot Q.top) : Q.Sub := ⟨Y, h⟩

variable (a b : Q.Sub)

theorem Sub.mem : a.val ∈ Set.Icc Q.bot Q.top := a.2
@[ext] theorem Sub.ext {a b : Q.Sub} (h : a.val = b.val) : a = b := Subtype.ext h
@[simp] theorem val_element (Y h) : (Q.elt Y h).val = Y := rfl
@[simp] theorem val_sup : (a ⊔ b).val = a.val ⊔ b.val := rfl
@[simp] theorem val_inf : (a ⊓ b).val = a.val ⊓ b.val := rfl
@[simp] theorem val_top : (⊤ : Q.Sub).val = Q.top := rfl
@[simp] theorem val_bot : (⊥ : Q.Sub).val = Q.bot := rfl
@[simp] theorem val_le_val {a b : Q.Sub} : a.val ≤ b.val ↔ a ≤ b := .rfl
@[simp] theorem val_within : a.val ≲ b.val := Q.torsion.mono a.mem.2 b.mem.1

instance : RankLattice Q.Sub where
  rk a := len a.val Q.bot
  rk_bot := by simp
  rk_sup_add_inf a b := len_modular_left a.mem.1 _ (val_within (a ⊔ b) ⊥)
  rk_strictMono a b h := by
    by_contra! n
    exact h.not_ge (le_of_len (Y := b.val) (Z := a.val) (val_within b a) (by linarith [len_add (X := b.val) (Y := a.val) (Z := Q.bot) a.mem.1 (val_le_val.2 h.le) (val_within b ⊥)]))

theorem rk_eq : rk a = len a.val Q.bot := rfl

theorem exc_eq_len_val : exc a b = len a.val b.val := by
  rw [exc, rk_eq, rk_eq, val_sup, ← len_add (X := a.val ⊔ b.val) b.mem.1 le_sup_right (val_within (a ⊔ b) ⊥)]; simp

theorem dist_eq : dist a b = len a.val b.val + len b.val a.val := by rw [dist_eq_excess_add_excess, exc_eq_len_val, exc_eq_len_val]
theorem isometry_val : Isometry (Sub.val (Q := Q)) := fun a b => by rw [edist_dist a, dist_eq, edist_eq_len] <;> simp
@[fun_prop] theorem continuous_val : Continuous (Sub.val (Q := Q)) := isometry_val.continuous

instance : CompleteSpace Q.Sub := Metric.complete_of_cauchySeq_tendsto fun u c => by
  obtain ⟨M, m, h⟩ := exists_limit Q.torsion (fun n => (u n).mem) <|
    squeeze_zero (by simp) (fun n => by simp [dist_eq]) (cauchySeq_iff_tendsto_dist_atTop_0.1 c)
  exact ⟨Q.elt M m, tendsto_iff_dist_tendsto_zero.2 (by simpa only [dist_eq, val_element] using h)⟩

theorem exists_tendsto [SemilatticeSup J] (Q : TorsionPair K ι) (m : Monotone Y ∨ Antitone Y) (i : J) (h : ∀ j, i ≤ j → Y j ∈ Set.Icc Q.bot Q.top) :
    ∃ M, Tendsto Y atTop (𝓝 M) := by
  have : Nonempty J := ⟨i⟩
  obtain ⟨a, t⟩ := GaussianFoundations.Flag.exists_tendsto (Y := fun j => Q.elt (Y (i ⊔ j)) (h _ le_sup_left))
    (m.imp (fun m _ _ l => m (sup_le_sup_left l i)) fun m _ _ l => m (sup_le_sup_left l i))
  exact ⟨a.val, ((continuous_val.tendsto a).comp t).congr' ((eventually_ge_atTop i).mono fun j l => by simp [l])⟩

end TorsionPair

theorem exists_tendsto_of_monotone [SemilatticeSup J] (m : Monotone Y) (h : ∀ j, Y j ≤ X) (i : J) (w : X ≲ Y i := by within) :
    ∃ M, Tendsto Y atTop (𝓝 M) := TorsionPair.exists_tendsto ⟨X, Y i, h i, w⟩ (.inl m) i fun j l => ⟨m l, h j⟩

def modSup (Y : J → K.Mod ι) : K.Mod ι := limUnder atTop fun F : Finset J => F.sup Y

def HasSup (Y : J → K.Mod ι) : Prop := ∃ M, Tendsto (fun F : Finset J => F.sup Y) atTop (𝓝 M)

theorem hasSup_of_le (h : ∀ j, Y j ≤ X) (i : J) (w : X ≲ Y i := by within) : HasSup Y := by
  classical exact exists_tendsto_of_monotone (fun _ _ => Finset.sup_mono) (fun _ => Finset.sup_le fun j _ => h j) {i} (by simpa)

namespace HasSup
variable (y : HasSup Y)
include y

theorem tendsto : Tendsto (fun F : Finset J => F.sup Y) atTop (𝓝 (modSup Y)) := tendsto_nhds_limUnder y

theorem le (j : J) : Y j ≤ modSup Y := ge_of_tendsto y.tendsto ((GaussianFoundations.Flag.eventually_mem_finset j).mono fun _ => Finset.le_sup)

theorem of_closed [Nonempty J] (c : IsClosed P) (s : ∀ M ∈ P, ∀ N ∈ P, M ⊔ N ∈ P) (h : ∀ j, Y j ∈ P) : modSup Y ∈ P :=
  c.mem_of_tendsto y.tendsto <| (GaussianFoundations.Flag.eventually_mem_finset (Classical.arbitrary J)).mono fun F m =>
    Finset.sup'_eq_sup ⟨_, m⟩ Y ▸ Finset.sup'_mem P s F _ Y fun j _ => h j

theorem lies (h : ∀ j, Lies S (Y j)) : Lies S (modSup Y) := Lies.of_tendsto y.tendsto (.of_forall fun _ => (Lies S).finsetSup fun j _ => h j)

end HasSup

theorem exists_isGreatest (c : IsClosed P) (s : ∀ M ∈ P, ∀ N ∈ P, M ⊔ N ∈ P) (z : Z ∈ P) (h : ∀ M ∈ P, M ≤ X) (w : X ≲ Z := by within) :
    ∃ M, IsGreatest P M :=
  have y := hasSup_of_le (fun M : P => h M.1 M.2) ⟨Z, z⟩ w
  have : Nonempty P := ⟨⟨Z, z⟩⟩
  ⟨_, y.of_closed c s Subtype.prop, fun M m => y.le ⟨M, m⟩⟩

theorem lies_of_isGreatest (m : IsGreatest P M) (c : S.Countable) (h : ∀ g : Equiv.Perm Site, (∀ s ∈ S, g s = s) → move g M ∈ P) : Lies S M :=
  lies_of_move_le c fun g f => m.2 (h g f)

def modInf (Y : J → K.Mod ι) : K.Mod ι := limUnder atTop fun F : Finset J => F.inf Y

def HasInf (Y : J → K.Mod ι) : Prop := ∃ M, Tendsto (fun F : Finset J => F.inf Y) atTop (𝓝 M)

namespace HasInf
variable (y : HasInf Y)
include y

theorem tendsto : Tendsto (fun F : Finset J => F.inf Y) atTop (𝓝 (modInf Y)) := tendsto_nhds_limUnder y

theorem le (j : J) : modInf Y ≤ Y j := le_of_tendsto y.tendsto ((GaussianFoundations.Flag.eventually_mem_finset j).mono fun _ => Finset.inf_le)

theorem lies (h : ∀ j, Lies S (Y j)) : Lies S (modInf Y) := Lies.of_tendsto y.tendsto (.of_forall fun _ => (Lies S).finsetInf fun j _ => h j)

end HasInf

theorem exists_isGreatest_zero {f : K.Mod ι → ℝ} (l : Z ≤ X) (z : f Z ≤ 0) (c : ContinuousOn f (Set.Icc Z X))
    (s : ∀ M ≤ X, ∀ N ≤ X, f (M ⊔ N) ≤ f M + f N) (w : X ≲ Z := by within) : ∃ M, IsGreatest {M | M ≤ X ∧ f M ≤ 0} M := by
  obtain ⟨M, m, g⟩ := exists_isGreatest (c.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := 0)))
    (fun M m N n => ⟨⟨le_sup_of_le_left m.1.1, sup_le m.1.2 n.1.2⟩, (s M m.1.2 N n.1.2).trans (add_nonpos m.2 n.2)⟩) ⟨⟨le_rfl, l⟩, z⟩ (fun _ m => m.1.2) w
  exact ⟨M, ⟨m.1.2, m.2⟩, fun N n => le_sup_right.trans (g ⟨⟨le_sup_left, sup_le l n.1⟩, (s Z l N n.1).trans (add_nonpos z n.2)⟩)⟩

end RankTwoForms.ValuedField
