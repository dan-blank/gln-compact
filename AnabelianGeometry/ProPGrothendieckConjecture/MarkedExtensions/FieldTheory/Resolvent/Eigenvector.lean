import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.PowerValueStatements
import ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open Multiplicative Topology
theorem exists_sub_algebraMap_mem_maximal {k S B : Type} [Field k] [IsAlgClosed k] [CommRing S] [CommRing B] [Algebra k S] [Algebra S B] [Algebra.FiniteType k S] [Algebra.IsIntegral S B]
    (m : Ideal B) [m.IsMaximal] (y : B) : ∃ c : k, y - algebraMap S B (algebraMap k S c) ∈ m := by
  have : (m.comap (algebraMap S B)).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal m
  let := Ideal.Quotient.field (m.comap (algebraMap S B))
  have : Module.Finite k (S ⧸ m.comap (algebraMap S B)) := finite_of_finite_type_of_isJacobsonRing _ _
  have a : (algebraMap k (S ⧸ m.comap (algebraMap S B))).IsIntegral := Algebra.IsIntegral.isIntegral
  have b : (algebraMap S B).IsIntegral := Algebra.IsIntegral.isIntegral
  obtain ⟨c, e⟩ := (IsAlgClosed.ringHom_bijective_of_isIntegral _ (a.trans _ _ (b.quotient (I := m)))).2 (Ideal.Quotient.mk m y)
  exact ⟨c, Ideal.Quotient.eq.1 e.symm⟩
variable {L Ω : Type} [Field L] [Field Ω] [IsAlgClosed Ω] [Algebra L Ω] [Algebra.IsAlgebraic L Ω]
end ProPGrothendieck.MarkedExtensions₂
