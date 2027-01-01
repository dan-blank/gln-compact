import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Defs
import Functoriality.SmallRank.EllipticCurves.GaloisImage.InertTraceZeroPlace
import Functoriality.SmallRank.EllipticCurves.GaloisImage.SplitPrimes
import Functoriality.SmallRank.EllipticCurves.GaloisImage.AuxiliaryPlaces
import Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
import Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnlinkedPrincipalSeries
import Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.HodgeTateCharacters
import Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Functoriality.SmallRank.EllipticCurves.GaloisImage.TeichmullerSection
import Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial IsDedekindDomain
open EllipticTateModule (SplC)
open EllipticTateModule.SolubleExtensionBadPlaces
noncomputable section
namespace TotallyRealModularity.SmoothingRotationAverages

theorem tr_of {a : Fld} (f : FiniteDimensional ℚ a) (h : ∀ c, PolarisedDeformation.GreenbergWilesCohomology.Conj c → c ∈ Gal a) : TR a := by
  refine ⟨f, ⟨fun v => ?_⟩⟩
  have := CharactersWithLocalConditions.nf a
  rw [NumberField.InfinitePlace.isReal_iff, NumberField.ComplexEmbedding.isReal_iff]
  obtain ⟨φ, hφ⟩ := AutomorphicRepresentationsGL.exists_ext a v.embedding
  obtain ⟨c, hc⟩ := exists_conj φ
  have h4 := h c ⟨φ, hc⟩
  ext x
  rw [NumberField.ComplexEmbedding.conjugate_coe_eq, ← hφ]
  exact (hc x).symm.trans (congrArg φ (mem_Gal.1 h4 x x.2))

theorem two_primes {P : Ideal Zb} (hP : P.IsMaximal) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (a : (p : Zb) ∈ P) (b : (q : Zb) ∈ P) : False := by
  obtain ⟨u, v, e⟩ : IsCoprime (p : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp hq).2 ne)
  have : ((u : Zb) * p + (v : Zb) * q) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → Zb) e
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (this ▸ P.add_mem (P.mul_mem_left _ a) (P.mul_mem_left _ b)))

theorem not_sq {d d₁ : ℕ} (hd : d.Prime) (h₁ : d₁.Prime) (ne : d ≠ d₁) : ¬ IsSquare (d * d₁) := fun ⟨r, e⟩ => by
  have dr : d ∣ r := (hd.dvd_mul.1 (e ▸ Nat.dvd_mul_right d d₁)).elim id id
  obtain ⟨t, rfl⟩ := dr
  have : d₁ = d * (t * t) := Nat.eq_of_mul_eq_mul_left hd.pos (by rw [e]; ring)
  exact ne ((Nat.prime_dvd_prime_iff_eq hd h₁).1 (this ▸ Nat.dvd_mul_right _ _))

theorem exD (B : Finset ℕ) (b : ℕ) : ∃ (d : ℕ) (δ : Qb), d.Prime ∧ b < d ∧ d % 8 = 7 ∧ δ ^ 2 = -(d : Qb) ∧
    (∀ p ∈ B, p.Prime → SplC p (IntermediateField.adjoin ℚ {δ})) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (d : Zb) ∉ P → Ine P ≤ Gal (IntermediateField.adjoin ℚ {δ}) := by
  obtain ⟨d, δ, hd, hb, h8, h2, sp, -, ine⟩ := (EllipticTateModule.sel EllipticTateModule.L.cheb).2 ⊥ B b (-1) inferInstance
  refine ⟨d, δ, hd, hb, ?_, ?_, sp, ine⟩
  · simp at h8; omega
  · rw [h2]; simp

end TotallyRealModularity.SmoothingRotationAverages
end
end
