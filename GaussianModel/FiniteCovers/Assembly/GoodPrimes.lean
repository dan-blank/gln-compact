import GaussianModel.FiniteCovers.Assembly.CoverTheorems

noncomputable section
namespace FiniteCoverTheory.Join
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Filter Topology LanglandsGroupTheory FiniteCoverTheory.Statement
open Maass.Legs (CoverPoint Restricts ConstantOrbits)
open GaussianFoundations.Motives (GalQ)

variable {L L' Ω : Lin} [World L] [World L'] [Tensor Ω] {Θ : Integers.Theta L} {Y Z : Flow} {N : Cover Θ Z} {M : Cover Θ Y} {p : Nat.Primes}

variable [Integers.Large L] [Integers.Large L']

theorem unramified (h : IsGood M p) (y : CoverPoint M Ω) (l : Y.HasLength y.periods (Real.log p)) : y.Unramified := fun u m pos => by
  obtain ⟨_, _, x, k, free⟩ := h
  obtain ⟨g, e⟩ := x.exists_conj y k free l
  simpa [mul_assoc, inv_mul_eq_one] using free (g⁻¹ * u * g) ((e _).2 (by simpa [mul_assoc])) (by simp [Y.pos_mul, pos])

variable [FiniteCoverConverse.HasInfinite]

theorem setting : Covers.Setting where
  world := exists_equipped
  closure := CountablyMany.exists_absolute
  infinite {_ _ _ Θ _} M h := by
    obtain ⟨Z, N, abs⟩ := CountablyMany.exists_absolute Θ
    obtain ⟨_, _, _, _, S, -, m, -⟩ := exists_stage h abs
    exact ⟨_, ((FiniteCoverConverse.HasInfinite.out S).choose_spec.map m).map (.of_restricts (abs.exists_restricts M).choose_spec)⟩
  good M lie := (eventually_unramified M (.id _) lie).mono fun p h =>
    have ⟨Ω, _, x, _, l⟩ := (isFrobenius_frob M p).point; ⟨Ω, _, x, l, h x l⟩
  frobenius := exists_frobenius
  labels _ _ _ _ _ _ _ h abs _ F _ _ := by
    obtain ⟨_, _, _, _, S, -, m, named⟩ := exists_stage h abs
    have := S.ground.large
    obtain ⟨k, _, ⟨e⟩⟩ := exists_subfield F
    exact ⟨⟨(named F k e).choose.comap (symm_id m) Function.surjective_id⟩, fun Λ => ⟨Λ.eventually_exists, fun _ ρ => exists_eigenvalues ρ⟩⟩

end FiniteCoverTheory.Join
