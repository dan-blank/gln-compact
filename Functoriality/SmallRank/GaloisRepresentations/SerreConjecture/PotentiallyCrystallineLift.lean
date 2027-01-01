import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.Defs
import Functoriality.SmallRank.GaloisRepresentations.SerreNebentypus.Deformations
import Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.TypeAndThorneRelation
import Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Defs
import Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.TameRelation
import Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.RegularFunctions
import Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.LiftingAtRepresentatives
import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.PotentialModularity
import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.DimensionCount
import Functoriality.SmallRank.PadicHodgeTheory.CrystallineLiftingRings.Dimension
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField
open PolarisedDeformation (integralCyclotomicChar Pt V van IsGeometricallyIrreducibleSet quotientKrullDim Lim Big Pol IsUnitaryConjSelfDual Fd kp Sph FieldTower₃ Spl tn eta)
open AutomorphicRepresentationsGL (Cusp)
open EllipticTateModule (IsOpenKernelHom IsValuationRingOf)
open TotallyRealModularity.SerreNebentypus (eQ eO IsTeichmullerCharacter dI)
open TotallyRealModularity.G (IsResiduallyAutomorphicOverCM LargeResidualData HasLargeImage₂ PotCrystallineOddWeightRep ResidualPotentialAutomorphy LgK entriesInPrimeField)
open AutomorphyLifting.E (Known IsAttachedHalfExponent hf IsPlaceCMType InfinityTypeMatchesHodgeTate htx HarrisFieldsEveryRank Fil stepProductWeight)
noncomputable section
namespace TotallyRealModularity.H
variable {l : ℕ} [Fact l.Prime]
def KnF : Prop := ∀ (l : ℕ) [Fact l.Prime] (L N₀ : Fld) [NumberField L] [IsCMField L] (ι : Ql l ≃+* ℂ) (ρb : Rep 2 (kl l))
  (B : Finset ℕ), l ≠ 2 → IsResiduallyAutomorphicOverCM ι L ρb → Big L ρb → FiniteDimensional ℚ N₀ →
  ∃ (K : Fld) (_ : NumberField K) (Φ : Set (Ideal Zb)) (a : ℤ) (π : Cusp K (Fin 2)) (r : Rep 2 (Ol l)), L ≤ K ∧
    kp L ≤ kp K ∧ AutomorphyLifting.IsDefiniteUnitaryBaseField l 4 K ∧ IsPlaceCMType l K Φ ∧ IsUnitaryConjSelfDual π ∧ InfinityTypeMatchesHodgeTate ι π (htx l Φ 2 2 a) ∧ (∀ P : Ideal Zb, P.IsMaximal → Sph π P) ∧
    IsAttachedHalfExponent π ι (hf 2) r ∧ Iso (Gal K) ρb (red r) ∧ Big K ρb ∧
    ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → loc K P ≤ Gal N₀
def PotCrystallineLiftingRingDimension : Prop := ∀ (n l : ℕ) [Fact l.Prime] (k k' : Fld) P (E : Cf l) (ρb : Rep n (kl l)) (R : CompleteNoetherianLocalAlgebra E) ρ h I,
  PerfectRingCohomology.UniversalLiftingRingData k P E ρb R ρ → k ≤ k' → FiniteDimensional ℚ k' → IsQuot (loc k P) R ρ (PadicHodge.D.S k k' P h) I →
  ∀ 𝔮 ∈ I.minimalPrimes, ((PerfectRingCohomology.dm n k P h + 1 : ℕ) : WithBot ℕ∞) ≤ quotientKrullDim R 𝔮
end TotallyRealModularity.H
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField
open PolarisedDeformation (eta c1)
open EllipticTateModule (IsOpenKernelHom IsValuationRingOf ez)
open TotallyRealModularity.SerreNebentypus (eQ IsTeichmullerCharacter)
noncomputable section
namespace TotallyRealModularity.H
variable {l : ℕ} [Fact l.Prime]
def Tame (F : Fld) (P : Ideal Zb) (ρb : Rep 2 (kl l)) : Prop :=
  (∃ e, ¬ l ∣ e ∧ ∀ g ∈ Ine P ⊓ Gal F, ρb g ^ e = 1) ∨ (GaloisComparison.qq F P : ZMod l) ^ 2 = 1
end TotallyRealModularity.H
end
end
section
open scoped Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing LocalLiftingRing.B
noncomputable section
namespace TotallyRealModularity.H.i
variable {l : ℕ} [Fact l.Prime]
local instance : CharP (kl l) l := AutomorphicRepresentationsGL.LB.char_kl
end TotallyRealModularity.H.i
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing Ideal PerfectRingCohomology PerfectRingCohomology.CrystallineLiftingDimension

namespace TotallyRealModularity.H
theorem dimP : PotCrystallineLiftingRingDimension := fun n l _ k k' P E ρb R ρ h I S kk fd' q 𝔮 m => by
  have nl := BreuilKisin.PointClosedness.p_notMem q m
  have fin := (finite_minimalPrimes_of_isNoetherianRing _ I).subset (Set.sdiff_subset (t := {𝔮}))
  obtain ⟨r, r1, r2⟩ : ∃ r ∈ fin.toFinset.inf id, r ∉ 𝔮 := SetLike.not_le_iff_exists.1 fun c => by
    obtain ⟨𝔭, a, b⟩ := m.1.1.inf_le'.1 c
    rw [Set.Finite.mem_toFinset] at a
    exact a.2 (le_antisymm b (m.2 a.1.1 b))
  obtain ⟨y, y1, y2⟩ := (dens l E R S.fd).1 𝔮 m.1.1 nl r r2
  obtain ⟨σ, hσ⟩ := ((ptInt l E R y S.fd).2.2 n _ ρb ρ S.univ.1).1
  obtain ⟨z, rfl⟩ := BreuilKisin.PointClosedness.exists_finiteExtensionPoint_pt_eq S.at' S.fd S.univ y
  have g := goodLoc l k P Fact.out S.at'.1 S.at'.2.1
  obtain ⟨R₁, ρ₁, u⟩ := univEx l n z.F _ ρb z.fd g (S.univ.1.over.mono z.le)
  obtain ⟨ψ, h1, h2, h3⟩ := A.alg.ext z.le S.fd g.1 S.univ R₁.complete R₁.lam u.1
  obtain ⟨I₁, q₁, s, -⟩ := BreuilKisin.kisin_potentially_crystalline_lifting_rings n l k P z.F ρb R₁ ρ₁ h S.at'.1 S.at'.2.1 S.at'.2.2 z.fd
    (S.large.mono z.le) u k' kk fd'
  have pt : ∀ (x : R₁.R →ₐ[OE z.F] Ql l) τ, IsPt (loc k P) ρ₁ (x : R₁.R →+* Ql l) τ →
      IsPt (loc k P) ρ (resPt z.le ψ h1 x : R.R →+* Ql l) τ := fun x τ p g hg => by
    rw [← p g hg, push, push, ← h3 g hg]; ext i j; rfl
  obtain ⟨x, x1, x2⟩ := A.alg.pt_in z.fd u (A.alg.pt_lift S.fd S.univ.1 hσ) fun g hg i j => by
    rw [← hσ g hg]; exact (z.x _).2.1
  have e := A.alg.pt_uniq S.fd g.1 S.univ (pt x σ x1) hσ fun _ _ => rfl
  have x3 : I₁ ≤ RingHom.ker x := (q₁.pts x σ x1).2 ((q.pts _ σ hσ).1 (m.1.2.trans y1))
  have := RingHom.ker_isPrime x
  obtain ⟨P₁, m₁, p1⟩ := exists_minimalPrimes_le x3
  have dd := (PolarisedDeformation.C.tanDim l _ R₁ I₁ x _ z.fd x3).2.2.1 x2 s
    (d.tanGe ⟨S.at', z.fd, S.large.mono z.le, u⟩ kk fd' q₁ x3) P₁ m₁ p1
  have := m₁.1.1
  have i1 : I ≤ P₁.comap ψ := fun a ha => m₁.1.2 (A.alg.quot_mem z.fd q₁ fun x' hx' => by
    obtain ⟨τ, p⟩ := ((ptInt l _ R₁ x' z.fd).2.2 n _ ρb ρ₁ u.1).1
    exact (q.pts _ τ (pt x' τ p)).2 ((q₁.pts x' τ p).1 hx') ha)
  obtain ⟨𝔭, m', p2⟩ := exists_minimalPrimes_le i1
  obtain rfl : 𝔭 = 𝔮 := by_contra fun c => y2 (by
    rw [← e]
    exact p1 (p2 (Finset.inf_le (f := id) (fin.mem_toFinset.2 ⟨m', c⟩) r1)))
  refine dd.trans (le_trans ?_ (PolarisedDeformation.ca1.quotientKrullDim_antitone p2))
  let := (quotientMap P₁ ψ le_rfl).toAlgebra
  have : Algebra.IsIntegral (R.R ⧸ P₁.comap ψ) (R₁.R ⧸ P₁) :=
    ⟨(finite_universal_baseChange z.le z.fd u ψ h1 h2 h3).to_isIntegral.quotient⟩
  exact PolarisedDeformation.ca1.dim_int
end TotallyRealModularity.H
end
