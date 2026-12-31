import GaussianModel.MaassForms.Reduction.ValuationRanks.Scales
import Mathlib.RingTheory.Idempotents

namespace Maass.Reduction.ValuationRanks.Valuations
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Filter Topology MeasureTheory
open GaussianFoundations.Places (val)
noncomputable section

variable {L : Lin} [World L] [Sheaves L] [Places L] {v : L.Place} {ϖ : Powers v} {E : SubField L} {J : Type} [Fintype J] {s t : ℝ}
  {d : J → L.Map Unit Unit} {K : J → L.Sub Unit} {φ ψ τ : Aut L} {P : L.Map Unit Unit}

variable (v) in
def integers : Subring (L.Map Unit Unit) where
  carrier := {a | pol (val v) a ≤ 0}
  one_mem' := pol_one.le
  zero_mem' := pol_zero.le
  mul_mem' h k := (pol_comp ..).trans (add_nonpos h k)
  add_mem' h k := (pol_add ..).trans (add_nonpos h k)
  neg_mem' h := by simpa using (HasValue.zero.sub (exists_value h).choose_spec).pol_eq.le

variable (v d K) in
structure IsSum (φ : Aut L) : Prop where
  pol : pol (val v) φ.1 ≤ 0
  range (j) : (φ.1 * d j).range = K j
  induced (j) : ∃ q ∈ integers v, ∀ u, q (φ.1 (d j u)) = d j u

variable [HasCopies L]

end
end Maass.Reduction.ValuationRanks.Valuations
