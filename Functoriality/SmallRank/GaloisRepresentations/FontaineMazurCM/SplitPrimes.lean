import Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.SimultaneousAvoidance
import Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.BigImageIrreducible
import Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.DualImage
import Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.GenericPrime
import Functoriality.SmallRank.NumberFields.Towers.CMFields
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph HasIwahoriFixedVector UnramifiedWithFrobeniusCharpoly Lrg kp Spl)
open TotallyRealModularity (hp2 pl)
noncomputable section
namespace ModularityOverCMFields.U
namespace SplitPrimesLargeImage
variable {l : ℕ} [Fact l.Prime]

section
open EllipticTateModule ModularityOverCMFields.FrobeniusPolynomialPairs
theorem qq_eq_prime_of_split {C : ℕ} {F : Fld} [NumberField F] (h : Lrg C l F) {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) :
    GaloisComparison.qq F P = l := by
  have := nf ⊥
  rw [BigImageIrreducibility.residueCard_eq_of_local_le hP bot_le (inf_le_left.trans (h.2 P hP hl))]
  exact card_bot Fact.out hP hl
end

theorem largeUnramifiedSplitPrime_of {C : ℕ} {F : Fld} [NumberField F] (h : Lrg C l F) (b : IsAdmissibleCMField F) : LargeUnramifiedSplitPrime C l F where
  lt := h.1
  unr := fun P hP hl => (Ine_le_Dec P).trans (h.2 P hP hl)
  spl := fun P hP hl => inf_le_left.trans (h.2 P hP hl)
  deg := fun P P' hP hP' hl hl' => by rw [qq_eq_prime_of_split h hP hl, qq_eq_prime_of_split h hP' hl']
  two := by
    by_contra hn
    push Not at hn
    obtain ⟨Q, hQ, qQ⟩ := AutomorphyLiftingStatement.exists_over (Fact.out : l.Prime)
    have all : ∀ g : G, g ∈ Gal (kp F) := fun g => by
      have m := BigImageIrreducibility.isMaximal_galois_smul₃ g hQ
      obtain ⟨u, hu, e⟩ := hn Q (g • Q) hQ m qQ (BigImageIrreducibility.natCast_mem_galois_smul (Gal_bot g) qQ)
      have d : u⁻¹ * g ∈ Dec Q := by
        show (u⁻¹ * g) • Q = Q
        rw [mul_smul, e, inv_smul_smul]
      have := Gal_anti (inf_le_left : kp F ≤ F) (h.2 Q hQ qQ d)
      simpa using mul_mem hu this
    have e : kp F = ⊥ := le_bot_iff.1 fun x hx => mem_of_fixed fun g _ => mem_Gal.1 (all g) x hx
    have := b.2.2
    rw [e, IntermediateField.finrank_bot] at this
    omega

end SplitPrimesLargeImage
end ModularityOverCMFields.U
