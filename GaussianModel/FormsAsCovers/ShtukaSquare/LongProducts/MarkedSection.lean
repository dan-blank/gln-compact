import GaussianModel.MaassForms.Variety.Divisor.Petridis
import GaussianModel.FormsAsCovers.ShtukaSquare.LongProducts.OperatorHulls
import GaussianModel.AllRanks.Variety.CommonDenominators

noncomputable section

namespace FormsAsCovers.Blur.Long
open GaussianFoundations GaussianFoundations.Galois Maass
open Maass.Fractions hiding tail

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {ε : ℝ}

open GaussianFoundations.Laurent Grand.Variety Grand.Volume QuaternionForms
open Submodule (subset_span)
open scoped Pointwise

variable [Products Ω] [Exact k] {S T : Finset (Op Ω)} {x y z : Op Ω} {c q p c' q' p' : Op k.lin}

local notation "K" => Op k.lin
local notation "ι" => emb (Op k.lin) (Op Ω)

theorem mul_const_mem (h : x ∈ sp K S) (c) : x * ι c ∈ sp K S := Submodule.smul_mem _ (MulOpposite.op c) h
theorem hull_singleton_le_iff {Y} : sp K {x} ≤ Y ↔ x ∈ Y := by simp [finsetSpan_le]
structure Flag (z : Op Ω) (c q p : K) (S : Finset (Op Ω)) : Prop where
  ne : p ≠ 0
  one : 1 ∈ S
  dvd : q ∣ c
  apart : Sep S {ι p}
  lo : sp K {z * ι c} = sp K (1 * {ι p})
  hi : sp K {z * ι q} = sp K (S * {ι p})

namespace Flag
variable (f : Flag z c q p S)
include f

theorem rep : Rep k (sys (ι q).range z.ker) S := ⟨_, p, f.ne, ⟨z, q, rfl, rfl⟩, f.apart, f.hi⟩

theorem copy (g : 𝔖) : Flag (g • z) (g • c) (g • q) (g • p) (g • S) :=
  ⟨(smul_ne_zero_iff_ne g).2 f.ne, Finset.mem_smul_finset.2 ⟨1, f.one, smul_one g⟩, map_dvd (MulSemiringAction.toRingHom 𝔖 K g) f.dvd, by simpa using f.apart.copy g,
    by simpa only [one_mul, Finset.smul_finset_singleton, map_smul, smul_mul'] using hull_smul_congr f.lo g,
    by simpa only [copy_mul, Finset.smul_finset_singleton, map_smul, smul_mul'] using hull_smul_congr f.hi g⟩

end Flag

end FormsAsCovers.Blur.Long
