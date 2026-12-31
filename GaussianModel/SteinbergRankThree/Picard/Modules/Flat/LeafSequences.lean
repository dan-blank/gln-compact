import GaussianModel.SteinbergRankThree.Picard.Modules.Flat.ThinStars
import GaussianModel.SteinbergRankThree.Picard.Modules.Defs

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed]
  (𝓕 : Family v.variety) (𝓛 : LeafFamily v) {Q : ℕ → Set Site} {J : ℕ}

structure LeafSequence where
  leaf : ℕ → Leaf v 𝓛.h
  (start step : ℝ)
  mem (n) : leaf n ∈ 𝓛.leaves
  width : HasWidth 𝓕 (fun n => (leaf n).frame 0) start
  wide (n) : 1 ≤ ((leaf n).frame 0).width
  one_le (n) : 1 ≤ (leaf n).step
  tendsto : Tendsto (fun n => (leaf n).step / 𝓕.unit n) 𝓕.𝒰 (𝓝 step)
  long (n) : n ≤ (leaf n).length

variable {𝓕 𝓛}

namespace LeafSequence

variable (B : LeafSequence 𝓕 𝓛)

abbrev frame (k n : ℕ) : Frame Ω G P := (B.leaf n).frame k

abbrev sites (n : ℕ) : Set Site := (B.leaf n).sites

theorem hasWidth (k : ℕ) : HasWidth 𝓕 (B.frame k) (B.start + k * B.step) := by
  have e : ∀ᶠ n in 𝓕.𝒰, (B.frame k n).width = _ := 𝓕.le_atTop ((eventually_ge_atTop k).mono fun n l => (B.leaf n).width_eq (l.trans (B.long n)))
  refine ⟨fun n => (B.leaf n).mem k, ?_, (B.width.tendsto.add (B.tendsto.const_mul _)).congr' (e.mono fun n e => by simp only [e]; ring)⟩
  filter_upwards [e, B.width.one_le] with n e l using e ▸ le_add_of_le_of_nonneg l (mul_nonneg k.cast_nonneg (B.leaf n).step_pos.le)

end LeafSequence

structure Fresh (B : Fin J → LeafSequence 𝓕 𝓛) (Q : ℕ → Set Site) : Prop where
  off (n j) : Disjoint ((B j).sites n) (Q n)
  pairwise (n) : Pairwise fun i j => Disjoint ((B i).sites n) ((B j).sites n)

theorem Fresh.cons {B : Fin J → LeafSequence 𝓕 𝓛} (f : Fresh B Q) {C : LeafSequence 𝓕 𝓛} (q : ∀ n, Disjoint (C.sites n) (Q n))
    (d : ∀ n j, Disjoint (C.sites n) ((B j).sites n)) : Fresh (Fin.cons C B) Q :=
  ⟨fun n => Fin.cases (q n) (f.off n), fun n => pairwise_fin_succ_iff.2 ⟨fun j => (d n j).symm, d n, f.pairwise n⟩⟩

variable {B : Fin J → LeafSequence 𝓕 𝓛} {R : ℕ → Frame Ω G P} {α : Fin J → ℕ → Profile G} (f : Fresh B Q) (m : ∀ n, R n ∈ v.frames)
  (l : ∀ n, (R n).sites ⊆ Q n) (t : ∀ j, IsThin S (α j))

@[simps] def Fresh.branch (n : ℕ) : Branch 𝓛 J :=
  ⟨R n, fun j => (B j).leaf n, (α · n), m n, fun j => (B j).mem n, fun j => (t j).ne_zero n, fun j => (f.off n j).symm.mono_left (l n), f.pairwise n⟩

theorem Fresh.thin (e : 𝓕.𝒰 = hyperfilter ℕ) (w : ∀ n, (R n).width = 𝓕.unit n) : Branch.Thin 𝓕.unit (f.branch m l t) := by
  have k {w : ℕ → ℝ} {a} (l : ∀ᶠ n in 𝓕.𝒰, 1 ≤ w n) (t : Tendsto (fun n => w n / 𝓕.unit n) 𝓕.𝒰 (𝓝 a)) :
      ∃ C, ∀ᶠ n in hyperfilter ℕ, w n ∈ Set.Icc 1 (C * 𝓕.unit n) :=
    ⟨a + 1, e ▸ l.and ((t.eventually_le_const (lt_add_one a)).mono fun n => (div_le_iff₀ (𝓕.unit_pos n)).1)⟩
  exact ⟨w, fun j => k (B j).width.one_le (B j).width.tendsto, fun j => k (.of_forall (B j).one_le) (B j).tendsto,
    fun j => tendsto_atTop_mono (B j).long Nat.hyperfilter_le_atTop, fun j => (t j).tendsto.mono_left Nat.hyperfilter_le_atTop⟩

end SteinbergRankThree.Picard.Modules
