import GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.Cancellation.Quotients
import GaussianModel.SteinbergRankThree.Picard.Modules.LimitTerms
import GaussianModel.SteinbergRankThree.Picard.Modules.FlatRoots
import GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.TwoFactors

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

noncomputable section

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {ι Λ : Type}
  {W : Windows v ι Λ} {𝓛 : LeafFamily v} {β : Profile G} {D : Finset Λ} {u : ℕ → ℝ} {a : Λ} {i j : ι}

@[simps] def Sheaves.test (M : Sheaves v ι Λ) (a : Λ) (i : ι) : Test v 0 :=
  { Test.zero (h := 0) (fun _ => M.frame a i) M.sites M.countable (fun _ => M.mem a i) fun _ => M.sites_le a i with
    frame _ := M.frame a i
    sites := M.sites
    space _ := (M.frame a i).space
    coef _ := ⊤
    rel _ := ⊥
    const_space _ := v.const_space (M.mem a i)
    const_coef _ := Class.top _
    on_space _ := On.mono (Frame.on_space _) (M.sites_le a i)
    on_coef _ := Class.top _
    le := by simp
    op_coef _ _ := le_top
    acts := ⟨nofun, nofun⟩ }

variable (W β D u a i j) in
structure Windows.Factors : Prop where
  one_le (n) : 1 ≤ u n
  large : Tendsto u (hyperfilter ℕ) atTop
  cell : IsCell S β
  mem : a ∈ D
  ne : i ≠ j
  left : W.width a i ≤ 2
  right : W.width a j ≤ 2

namespace Windows.Factors

variable (f : W.Factors β D u a i j)

include f

theorem symm : W.Factors β D u a j i := { f with ne := f.ne.symm, left := f.right, right := f.left }

theorem sized (n) : Sized v (u n) 2 ((W.sheaves D (u n)).frame a i) := by
  refine ⟨Sheaves.mem .., ?_, ?_⟩ <;> rw [W.width_eq i (f.one_le n) f.mem] <;> nlinarith [f.one_le n, f.left, W.one_le a i]

@[simps] def pair : Pair v u β where
  T n := (W.sheaves D (u n)).frame a i
  T' n := (W.sheaves D (u n)).frame a j
  R n := (W.sheaves D (u n)).sites
  __ := f
  sized := f.sized
  sized' := f.symm.sized
  countable _ := Sheaves.countable _
  le _ := Sheaves.sites_le _ _ _
  le' _ := Sheaves.sites_le _ _ _
  disjoint _ := Sheaves.disjoint _ a f.ne

end Windows.Factors

end

end SteinbergRankThree.Picard.Modules
