import GaussianModel.SteinbergRankThree.Picard.Modules.Flat.StableDimension.FillingLemma
import GaussianModel.SteinbergRankThree.Picard.Modules.Flat.LeafwiseExact
import GaussianModel.SteinbergRankThree.Picard.Modules.Flat.InvertibleBundles.Roofs

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations Maass Hodge Variety Family Flat Inverse Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed]

variable (v)

noncomputable def Inverse.thinning : Thinning v 1 := (nonempty_thinning v one_pos).some

def Inverse.Roomy (u : ℕ → ℕ) : Prop :=
  ∀ k j : ℕ, 0 < j → ∀ᶠ n in hyperfilter ℕ, ∀ Z, Stack v Z (j * u n) 1 → Cert v k ((thinning v).q n) (j * u n) Z

def units : Filter (ℕ → ℝ) where
  sets := {T | ∃ s : ℕ → Set ℕ, (∀ n, s n ∈ multiples) ∧ ∀ u : ℕ → ℕ, (∀ n, u n ∈ s n) → Roomy v u → (fun n => (u n : ℝ)) ∈ T}
  univ_sets := ⟨fun _ => .univ, by simp⟩
  sets_of_superset h s := h.imp fun _ h => ⟨h.1, fun u m r => s (h.2 u m r)⟩
  inter_sets := fun ⟨_, s, h⟩ ⟨_, t, k⟩ => ⟨_, fun n => inter_mem (s n) (t n), fun u m r => ⟨h u (m · |>.1) r, k u (m · |>.2) r⟩⟩

instance : (units v).NeBot := ⟨fun h => by
  obtain ⟨s, m, h⟩ := empty_mem_iff_bot.2 h
  choose N p m using m
  obtain ⟨k, c, t⟩ := ((slow_of_eventually ((eventually_gt_atTop 0).mono fun _ z => (thinning v).eventually_roofs_thin_products z p)).and slow_tendsto).exists
  obtain ⟨M, c⟩ := skolem.1 c
  refine h _ (fun n => m n _ (M n).pos) fun i j z => ?_
  filter_upwards [c, t.eventually_ge_atTop i, t.eventually_ge_atTop j] with n c a b Z x using (c j (mem_Ioc.2 ⟨z, b⟩) Z x).mono a⟩

variable {v} {B B' : (ℕ → ℝ) → ℕ → Sys Ω} {ξ ξ' : v.variety.Cl}

variable (b : IsBundle B ξ) (b' : IsBundle B' ξ') (e : ξ + ξ' = v.H)
include b b' e

end SteinbergRankThree.Picard.Modules
