import GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Defs
import GaussianModel.MaassForms.Variety.Hull.Basic

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset Hulls

variable {F : Lin} [Tensor F] {k : SubField F} {P : Sys F} {T T' : Set Site} {N A R : F.Sub Unit} {B : Fibre k} {I J : B.κ.Sub Unit} {Λ c : ℝ}

namespace Layout

theorem nonempty (P : Sys F) (t : T.Countable) : Nonempty (Layout P T) :=
  let ⟨N, A, S, s, d, n, a, e⟩ := P.exists_off t
  let ⟨g, c, _⟩ := exists_copies ℕ s t Set.countable_empty d.symm
  ⟨N, A, S, g, e, s, t, n, a, c⟩

variable (l : Layout P T)

theorem sys_source (n : On T N) (a : On T A) (m) : sys (l.source m N) (l.kernel m A) = P * sys N A ^ m := by
  have := l.on_N; have := l.on_A; have := l.copies
  induction m with
  | zero => simp [source, kernel, l.sys_eq]
  | succ m h =>
    rw [pow_succ, ← mul_assoc, ← h, ← sys_perm (l.g m) N A, mul_comm, sys_mul (On.image n _) (On.image a _)] <;> simp only [source, kernel]
    · simp [range_add_one, inf_left_comm, sup_left_comm]
    all_goals have := notMem_range_self (n := m); sites

theorem source_mem (p : k l.N) (n : k N) (m) : k (l.source m N) := k.inf p (k.finsetInf fun _ _ => k.perm_mem _ n)

end Layout

end SteinbergRankThree.Gauss
