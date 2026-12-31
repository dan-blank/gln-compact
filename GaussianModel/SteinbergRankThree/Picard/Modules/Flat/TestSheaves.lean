import GaussianModel.SteinbergRankThree.Picard.Modules.Flat.LeafwiseExact

namespace SteinbergRankThree.Picard.Modules.Flat

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge Filter Topology Finset

noncomputable section

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed]
  (𝓕 : Family v.variety) {h a : ℕ} {R : ℕ → Frame Ω G P} {β γ : ℕ → Profile G}

variable (R γ) in
structure IsStem : Prop where
  mem (n) : R n ∈ v.frames
  width (n) : (R n).width = 𝓕.unit n
  one_le (n) : 1 ≤ 𝓕.unit n
  thin : IsThin S γ

variable (h R β) in
structure TestSheafData where
  test : ℕ → Test v h
  κ : ℕ → ℝ
  apart (n) : Disjoint (test n).sites (R n).sites
  fits (n) : S.Fits (R n) (β n)
  fits_test {a : ℕ} (n) : a ≤ h → S.Fits ((test n).frame a) (β n)
  pos (n) : 0 < κ n
  size {a : ℕ} : a ≤ h → ∃ C, ∀ᶠ n in 𝓕.𝒰, rk ((test n).frame a).space * exc ((test n).coef a) ((test n).rel a) ≤ C * κ n

variable {𝓕} (s : IsStem 𝓕 R γ) {g : Copy v.variety} {κ ω : ℕ → ℝ} {M Z : ℕ → Ω.Sub Unit} {Q : ℕ → Set Site}

namespace IsStem

abbrev copy : Copy v.variety := padCopy s.mem γ

include s in
theorem hasWidth : HasWidth 𝓕 R 1 := .of_eq s.mem one_pos (by simp [s.width])

include s in
theorem fits {α} (t : IsThin S α) (n) : S.Fits (R n) (α n) := ⟨v.subset (s.mem n), t.small n, s.width n ▸ (t.wide n).trans (s.one_le n)⟩

theorem rank_eq (n) : s.copy.rank n = (R n).unit * (γ n).area := by simpa [Surface.Var.pad, Copy.rank] using v.rank_pad (s.fits s.thin n)

theorem rank_pos (n) : 0 < s.copy.rank n := s.rank_eq n ▸ mul_pos (R n).unit_pos (s.thin.area_pos n)

theorem mild : 𝓕.Mild s.copy.sys := .of_width (s.hasWidth.width s.thin one_lt_two)

theorem tempered : 𝓕.Tempered s.copy.rank s.copy.source s.copy.kernel :=
  Family.Sized.tempered ⟨s.rank_pos, s.copy.const, s.copy.field, 1, .of_forall fun _ => (one_mul _).ge⟩ fun _ => s.mild.modest

end IsStem

namespace TestSheafData

variable (X : TestSheafData 𝓕 h R β)

abbrev frame (a n : ℕ) : Frame Ω G P := (X.test n).frame a

abbrev rel (a n : ℕ) : Ω.Sub Unit := (X.test n).rel a

abbrev coef (a n : ℕ) : Ω.Sub Unit := (X.test n).coef a ⊔ X.rel a n

abbrev whole (a n : ℕ) : Ω.Sub Unit := (X.frame a n).space ⊓ X.coef a n

abbrev sites (n : ℕ) : Set Site := (X.test n).sites ∪ (R n).sites

def edge (a n : ℕ) : Ω.Sub Unit := if a ≤ h then (R n).D (X.frame a n) (β n) else ⊥

theorem on_coef (a n) : On ((X.test n).sites \ (X.frame a n).sites) (X.coef a n) := Class.sup _ ((X.test n).on_coef a) ((X.test n).on_rel a)

theorem on_rel (a n) : On (X.test n).sites (X.rel a n) := On.mono ((X.test n).on_rel a) Set.sdiff_subset

theorem on_frame (a n) : On (X.test n).sites (X.frame a n).space := On.mono (Frame.on_space _) ((X.test n).sites_le a)

theorem on_whole (a n) : On (X.test n).sites (X.whole a n) := Class.inf _ (X.on_frame a n) (On.mono (X.on_coef a n) Set.sdiff_subset)

theorem const_coef (a n) : v.const (X.coef a n) := Class.sup _ ((X.test n).const_coef a) ((X.test n).const_rel a)

theorem const_whole (a n) : v.const (X.whole a n) := Class.inf _ (v.const_space ((X.test n).mem a)) (X.const_coef a n)

theorem excess_coef_eq_excess_test_coef (a n) : exc (X.coef a n) (X.rel a n) = exc ((X.test n).coef a) (X.rel a n) := by simp [exc, coef]

theorem constants (l : a ≤ h) (d : ∀ n, Disjoint (X.test n).sites (Q n)) : 𝓕.Constants X.κ Q (X.whole a) (X.rel a) := by
  refine ⟨⟨X.pos, X.const_whole a, fun n => v.const_le ((X.test n).const_rel a), ?_⟩, fun n => (X.test n).const_rel a,
    fun n => On.compl (X.on_whole a n) (d n).symm, fun n => On.compl (X.on_rel a n) (d n).symm⟩
  refine (X.size l).imp fun C k => k.mono fun n => le_of_eq_of_le ?_
  simpa [X.excess_coef_eq_excess_test_coef] using excess_inf_sup_of_on_compl₂ (X.frame a n).on_space (Class.bot _) (On.mono (X.on_coef a n) fun _ => And.right) (On.mono ((X.test n).on_rel a) fun _ => And.right)

def sheaf (a : ℕ) : Sheaf v.variety where
  source n := (R n).space ⊓ X.whole a n
  kernel n := (R n).K v.pt (γ n) ⊔ X.rel a n
  top n := (X.test n).space a ⊓ (R n).space
  bot n := X.rel a n ⊔ X.edge a n
  sites := X.sites
  countable n := (X.test n).countable.union (R n).countable
  const n := Class.inf _ (s.copy.const n) (X.const_whole a n)
  field n := Class.sup _ (s.copy.field n) (v.const_le ((X.test n).const_rel a))
  on_source n := Class.inf _ (On.mono (R n).on_space Set.subset_union_right) (On.mono (X.on_whole a n) Set.subset_union_left)
  on_kernel n := Class.sup _ (On.mono ((R n).on_K ..) Set.subset_union_right) (On.mono (X.on_rel a n) Set.subset_union_left)
  le n := le_inf inf_le_right (inf_le_of_left_le (((X.test n).le a).trans (inf_le_inf_left _ le_sup_left)))
  const_top n := Class.inf _ ((X.test n).const_space a) (s.copy.const n)
  const_bot n := Class.sup _ ((X.test n).const_rel a) <| by
    unfold edge; split
    exacts [v.const_D (s.mem n) ((X.test n).mem a) ((X.apart n).symm.mono_right (Test.sites_le ..)) (X.fits n) (X.fits_test n ‹_›), Class.bot _]
  on_top n := Class.inf _ (On.mono ((X.test n).on_space a) Set.subset_union_left) (On.mono (R n).on_space Set.subset_union_right)
  on_bot n := Class.sup _ (On.mono (X.on_rel a n) Set.subset_union_left) <| by
    unfold edge; split
    exacts [On.mono (Frame.on_D ..) (Set.union_subset Set.subset_union_right (((X.test n).sites_le a).trans Set.subset_union_left)), Class.bot _]

abbrev unit : ℕ → ℝ := s.copy.rank * X.κ

theorem tempered (l : a ≤ h) : 𝓕.Tempered (X.unit s) (X.sheaf s a).source (X.sheaf s a).kernel :=
  s.tempered.const (X.constants l X.apart) fun n => ⟨s.copy.on_source n, s.copy.on_kernel n⟩

theorem mul_source : ((X.sheaf s a).mul g).source = (s.copy.mul g).source ⊓ X.whole a := funext fun _ => inf_right_comm ..

theorem mul_kernel : ((X.sheaf s a).mul g).kernel = (s.copy.mul g).kernel ⊔ X.rel a := funext fun _ => sup_right_comm ..

variable (o : g.Off X.sites)
include o

theorem apart_mul (n) : Disjoint (X.test n).sites ((s.copy.mul g).sites n) := (X.apart n).union_right ((o.disjoint n).mono_left Set.subset_union_left)

variable (l : a ≤ h) (m : ∀ n, On ((s.copy.mul g).sites n) (M n))
include l m

theorem relations (y : 𝓕.Mild g.sys) (p : ∀ n, 0 < ω n) (r : 𝓕.Relations (s.copy.rank * g.rank) ω (s.copy.mul g).source (s.copy.mul g).kernel M) :
    𝓕.Relations (X.unit s * g.rank) ω ((X.sheaf s a).mul g).source ((X.sheaf s a).mul g).kernel (M ⊔ X.rel a) := by
  rw [mul_source, mul_kernel, mul_right_comm]
  exact r.mul_const p (s.tempered.mul (o.mono fun _ => Set.subset_union_right) y).toSized (X.constants l (X.apart_mul s o))
    fun n => ⟨Copy.on_source _ n, Copy.on_kernel _ n, m n⟩

end TestSheafData

end

end SteinbergRankThree.Picard.Modules.Flat
