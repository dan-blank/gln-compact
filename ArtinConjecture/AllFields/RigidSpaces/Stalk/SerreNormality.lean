import ArtinConjecture.SolubleLayers.Algebra.Normality.NormalDomains
import ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.FlatColonIdeals
namespace ArtinAllFields.Stalk
open IsLocalRing ArtinSoluble nonZeroDivisors

variable {A B : Type} [CommRing A] [CommRing B] [IsNoetherianRing A] [IsNoetherianRing B]

theorem exists_mem_ideal_nonZeroDivisors {I : Ideal A} (h : ∀ z, (∀ a ∈ I, z * a = 0) → z = 0) : ∃ a ∈ I, a ∈ A⁰ := by
  by_contra! n
  obtain ⟨z, m, ne⟩ := SetLike.exists_of_lt (Ideal.bot_lt_annihilator_of_disjoint_nonZeroDivisors (Set.disjoint_left.2 n))
  exact ne (h z fun a ha => congrArg Subtype.val (Module.mem_annihilator.1 m ⟨a, ha⟩))

def NormalAt (Q : Ideal B) [Q.IsPrime] : Prop := IsDomain (Localization.AtPrime Q) ∧ IsIntegrallyClosed (Localization.AtPrime Q)

variable [Algebra A B] [Module.Flat A B]
  (H : ∀ (Q : Ideal B) [Q.IsPrime], IsRegularLocalRing (Localization.AtPrime (Q.comap (algebraMap A B))) → NormalAt Q)
include H

end ArtinAllFields.Stalk
