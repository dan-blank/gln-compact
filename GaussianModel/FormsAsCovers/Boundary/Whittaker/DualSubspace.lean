import GaussianModel.FormsAsCovers.Boundary.WhittakerInduction.SmallBump
import GaussianModel.FormsAsCovers.Boundary.UnitHalves.Basic
import GaussianModel.AllRanks.Chain.Structure
import GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.StoppingTimeDivisor
import GaussianModel.AllRanks.EntryTimes.Divisors
import Mathlib.Analysis.Normed.Group.FunctionSeries

namespace FormsAsCovers.Boundary.Whittaker
open Grand Grand.Limit Grand.𝔸 Filter Topology Set
open Matrix hiding vec
open Grand.Chain (box)
open GaussianFoundations.Ideles (Adele)
variable {P : Type} {n j : ℕ} [HasField n] {S : Support P n} {early late : Test (Fin n) ℝ →ₗ[ℝ] P → ℝ} {𝓕 : Filter (P × ℝ)} {x y : AdelicVector n}
  {g g' : Test (Fin n) ℝ} {Λ : Frame n j}

structure Beyond (S : Support P n) (𝓕 : Filter (P × ℝ)) : Prop where
  lt (R : ℝ) {Z} : Small S.chain Z → ∀ᶠ q in 𝓕, R * S.band q.1 + Z q.1 < q.2
  le {a} : a ∈ S.cells → ∀ᶠ q in 𝓕, q.2 ≤ a q.1

def IsPersistentVector (late : Test (Fin n) ℝ →ₗ[ℝ] P → ℝ) (𝓕 : Filter (P × ℝ)) (x : AdelicVector n) : Prop := ∀ g, IsBump g x → ∀ᶠ q in 𝓕, q.2 ≤ late g q.1

theorem isPersistentVector_zero : IsPersistentVector late 𝓕 0 := fun _ b => by simpa [b.zero] using b.pos

variable [Divisors P]

variable (S late) in
structure Spans : Prop where
  sub {𝓕 : Filter _} {x y : AdelicVector n} : Beyond S 𝓕 → IsPersistentVector late 𝓕 x → IsPersistentVector late 𝓕 y → IsPersistentVector late 𝓕 (x - y)
  smul {𝓕 : Filter _} {x : AdelicVector n} (a : Fld n) : Beyond S 𝓕 → IsPersistentVector late 𝓕 x → IsPersistentVector late 𝓕 (algebraMap _ (Adele (Fld n)) a • x)
  narrow : ∃ U ∈ 𝓝 (0 : AdelicVector n), ∀ 𝓕, 𝓕.NeBot → Beyond S 𝓕 → ∀ x ∈ U, IsPersistentVector late 𝓕 x → x = 0

theorem Spans.sum (s : Spans S late) (b : Beyond S 𝓕) (a : ∀ i, IsPersistentVector late 𝓕 (Λ i)) (ξ : Fin j → Fld n) :
    IsPersistentVector late 𝓕 (∑ i, algebraMap _ (Adele (Fld n)) (ξ i) • Λ i) :=
  Finset.sum_induction _ _ (fun _ _ x y => by simpa using s.sub b x (s.sub b isPersistentVector_zero y)) isPersistentVector_zero fun i _ => s.smul _ b (a i)

variable {c : P → Chain n} {w r : ℝ} {D M : ℕ}

end FormsAsCovers.Boundary.Whittaker
