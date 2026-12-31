import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.TorsionLevels
noncomputable section
open Filter Topology ArtinSoluble.C.Rec ArtinSoluble.C.Rec.Disc
open scoped Nat
namespace ArtinSoluble.Z.K.ResidueDiscCover
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {ι G V : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [AddCommGroup V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [T2Space V]

namespace Frame

variable {S : Frame p ι G V} {𝒰 : Subalgebra ℂ_[p] (G → ℂ_[p])} {ρ ε : ℝ}

theorem Lvl.sys_iff (L : Lvl S 𝒰) : S.D.IsSys L.t ↔
    S.D.defIdeal _ ≤ (Ideal.span (insert (p : S.D.int) (Set.range fun i => ⟨_, L.int _ (L.par i).1⟩))).radical :=
  isSys_iff fun i => ⟨_, L.int _ (L.par i).1⟩

structure Exhaust (L : ℕ → Lvl S 𝒰) : Prop where
  approx : ∀ f ∈ 𝒰, f ∈ S.D.int → ∀ ε > 0, ∀ᶠ N in atTop, ∃ g ∈ (L N).R, ∀ x, ‖f x - g x‖ ≤ ε
  onto : ∀ f ∈ S.D.int, S.D.Approx {g | g ∈ 𝒰 ∧ g ∈ S.D.int} f

theorem def_fg : (S.D.defIdeal (padicComplexIntegers₄ p)).FG := Submodule.fg_span ((Set.finite_range _).insert _)

namespace Exhaust
variable {L : ℕ → Lvl S 𝒰} (E : Exhaust L)
include E

theorem sys : ∀ᶠ N in atTop, S.D.IsSys (L N).t := by
  obtain ⟨ε, ε0, H⟩ := Ser.exists_mem_pow (padicComplexIntegers₄ p) S.D one_half_pos one_half_lt_one 2
  choose f m c using fun i => E.onto _ (T_mem i 1) _ one_half_lt_one ε ε0
  filter_upwards [eventually_all.2 fun i => E.approx _ (m i).1 (m i).2 ε ε0] with N h
  generalize L N = L at h
  refine L.sys_iff.2 (le_trans (Submodule.le_of_le_smul_of_le_jacobson_bot def_fg (IsAdicComplete.le_jacobson_bot (S.D.defIdeal (padicComplexIntegers₄ p))) ?_) Ideal.le_radical)
  refine Ideal.span_le.2 (Set.insert_subset (Ideal.mem_sup_left (Ideal.subset_span (.inl rfl))) (Set.range_subset_iff.2 fun i => ?_))
  obtain ⟨g, m, l⟩ := h i
  obtain ⟨u, m, e⟩ := L.span g m
  rw [smul_eq_mul, ← sq]
  refine Submodule.mem_sup.2 ⟨∑ j, ⟨_, L.int _ (m j)⟩ * ⟨_, L.int _ (L.par j).1⟩,
    sum_mem fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (.inr ⟨j, rfl⟩)), _, H _ fun x b => ?_, add_sub_cancel _ _⟩
  convert Ser.sub_le' (Ser.add_le' (c i x b) (l x)) (Ser.add_le' (c i 0 (by simp [S.rad_zero])) (l 0)) using 2
  simp [var, ← e, norm_le_zero_iff.1 ((ReciprocityFractions.le_rad 0 i).trans S.rad_zero.le)]; ring

variable (θ : 𝒰 →ₐ[ℂ_[p]] G → ℂ_[p]) (hol : ∀ f, θ f ∈ S.D.hol) (bd : ∀ (f : 𝒰) (r : ℝ), (∀ x, ‖f.1 x‖ ≤ r) → ∀ x, ‖θ f x‖ ≤ r)
  (zero : ∀ f, θ f 0 = f.1 0)
include hol bd zero

end Exhaust
end Frame
end ArtinSoluble.Z.K.ResidueDiscCover
