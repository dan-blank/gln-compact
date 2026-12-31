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
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
open TotallyRealModularity.NebentypusAwayFromL (om toZMod_teichmullerCharacter teichmullerCharacter_pow_sub_one sc sc_comm sc_det sc_map sc_val)
open EllipticTateModule.BigImagePersistence (zmodCastToCharField f_eq)
open EllipticTateModule (zO)
noncomputable section
namespace TotallyRealModularity.H.v
variable {l : ℕ} [Fact l.Prime]

section grp
variable {Γ : Type} [Group Γ] (T W : Γ)
def PowZModVal (b : ZMod l) : Γ := T ^ b.val
def OneOrElement (e : ZMod l) : Γ := if e = 1 then 1 else W
def CosetRepresentative₃ (b e : ZMod l) : Γ := OneOrElement W e * PowZModVal T b
variable {T W}
theorem powZModVal_add (hT : T ^ l = 1) (b b' : ZMod l) : PowZModVal T (b + b') = PowZModVal T b * PowZModVal T b' := by
  rw [PowZModVal, ZMod.val_add, ← pow_eq_pow_mod _ hT, pow_add]; rfl
theorem powZModVal_zero : PowZModVal T (0 : ZMod l) = 1 := by simp [PowZModVal]
theorem Tz_neg_eq_inv (hT : T ^ l = 1) (b : ZMod l) : PowZModVal T (-b) = (PowZModVal T b)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← powZModVal_add hT, neg_add_cancel, powZModVal_zero])
theorem powZModVal_mul_involution (hT : T ^ l = 1) (hW : W * W = 1) (hWT : W * T * W = T⁻¹) (b : ZMod l) :
    PowZModVal T b * W = W * PowZModVal T (-b) := by
  have hi : W⁻¹ = W := inv_eq_of_mul_eq_one_left hW
  have h1 : W * T ^ b.val * W = (T ^ b.val)⁻¹ := by
    have := conj_pow (a := W) (b := T) (i := b.val)
    rw [hi, hWT, inv_pow] at this
    exact this.symm
  rw [Tz_neg_eq_inv hT, PowZModVal, ← h1, ← mul_assoc, ← mul_assoc, hW, one_mul]
theorem Ps_mul (h2 : (1 : ZMod l) ≠ -1) (hT : T ^ l = 1) (hW : W * W = 1) (hWT : W * T * W = T⁻¹) {b b' e e' : ZMod l}
    (he : e = 1 ∨ e = -1) (he' : e' = 1 ∨ e' = -1) : CosetRepresentative₃ T W b e * CosetRepresentative₃ T W b' e' = CosetRepresentative₃ T W (b' + b * e') (e * e') := by
  have w1 : OneOrElement W (1 : ZMod l) = 1 := by simp [OneOrElement]
  have w2 : OneOrElement W (-1 : ZMod l) = W := by simp [OneOrElement, h2.symm]
  rcases he' with rfl | rfl
  · simp only [CosetRepresentative₃, w1, one_mul, mul_one, powZModVal_add hT, add_comm b', mul_assoc]
  · have e1 : OneOrElement W e * W = OneOrElement W (e * -1) := by
      rcases he with rfl | rfl
      · simp [w1, w2]
      · simp [w1, w2, hW]
    have e2 : PowZModVal T (b' + b * -1) = PowZModVal T (-b) * PowZModVal T b' := by rw [mul_neg_one, add_comm, powZModVal_add hT]
    simp only [CosetRepresentative₃, w2]
    rw [e2, ← e1, mul_assoc (OneOrElement W e), ← mul_assoc (PowZModVal T b), powZModVal_mul_involution hT hW hWT]
    simp only [mul_assoc]
end grp

end TotallyRealModularity.H.v
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing Matrix.GeneralLinearGroup
open TotallyRealModularity.NebentypusAwayFromL (om toZMod_teichmullerCharacter teichmullerCharacter_pow_sub_one sc sc_comm sc_det sc_map sc_val)
open TotallyRealModularity.SerreNebentypus (eQ eZ)
open EllipticTateModule.BigImagePersistence (zmodCastToCharField f_eq)
open EllipticTateModule (zO IsOpenKernelHom)
noncomputable section
namespace TotallyRealModularity.H.v
variable {l : ℕ} [Fact l.Prime]

theorem U_pow {K : Type} [CommRing K] (n : ℕ) : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) K) ^ n = !![1, (n : K); 0, 1] := by
  induction n with
  | zero => simp [Matrix.one_fin_two]
  | succ n ih =>
    rw [pow_succ, ih]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem res_Ps {T W : GL (Fin 2) (Ol l)} (hT : (map (residue (Ol l)) T).val = !![1, 1; 0, 1])
    (hW : W.val = !![1, 0; 0, -1]) (h2 : (1 : ZMod l) ≠ -1) (b : ZMod l) {e : ZMod l} (he : e = 1 ∨ e = -1) :
    (map (residue (Ol l)) (CosetRepresentative₃ T W b e)).val = !![1, zmodCastToCharField l b; 0, zmodCastToCharField l e] := by
  have t1 : (map (residue (Ol l)) (PowZModVal T b)).val = !![1, zmodCastToCharField l b; 0, 1] := by
    rw [PowZModVal, map_pow, Units.val_pow_eq_pow_val, hT, U_pow]
    congr 2
    rw [← map_natCast (zmodCastToCharField l), ZMod.natCast_zmod_val]
  rw [CosetRepresentative₃, map_mul, Units.val_mul, t1]
  rcases he with rfl | rfl
  · simp [OneOrElement, Matrix.one_fin_two]
  · have w2 : (map (residue (Ol l)) (OneOrElement W (-1 : ZMod l))).val = !![1, 0; 0, -1] := by
      have : OneOrElement W (-1 : ZMod l) = W := by simp [OneOrElement, h2.symm]
      rw [this]
      show W.val.map (residue (Ol l)) = _
      rw [hW]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [w2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem rep_of {H : Subgroup G} {σ : Rep 2 (Ol l)} (h : IsOpenKernelHom H σ) : IsRep H σ := by
  obtain ⟨hh, N, fd, hN⟩ := h
  refine ⟨hh, fun g₀ hg₀ => ?_⟩
  have hW : IsOpen {g : G | g₀⁻¹ * g ∈ Gal N} := (isOpen_Gal N).preimage (continuous_const.mul continuous_id)
  have ev : (fun g => ((gen σ g).val : Matrix (Fin 2) (Fin 2) (Ql l))) =ᶠ[nhdsWithin g₀ H] fun _ => (gen σ g₀).val := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hW.mem_nhds (show g₀⁻¹ * g₀ ∈ Gal N by simp [one_mem])),
      self_mem_nhdsWithin] with g h1 h2
    have h3 : g₀⁻¹ * g ∈ H := mul_mem (inv_mem hg₀) h2
    have e : σ g = σ g₀ := by
      have := hh g₀ hg₀ _ h3
      rwa [mul_inv_cancel_left, hN _ ⟨h3, h1⟩, mul_one] at this
    simp only [gen, e]
  exact continuousWithinAt_const.congr_of_eventuallyEq ev rfl

theorem eq_one_of_pow_eq_one_of_residue_eq_one {x : Ol l} {n : ℕ} (hn : ¬ l ∣ n) (h : x ^ n = 1) (e : residue (Ol l) x = 1) : x = 1 := by
  have g := geom_sum_mul x n
  rw [h, sub_self, mul_eq_zero] at g
  rcases g with g | g
  · have := congrArg (residue (Ol l)) g
    simp [map_sum, e] at this
    exact absurd ((CharP.cast_eq_zero_iff (kl l) l n).1 this) hn
  · exact sub_eq_zero.1 g

end TotallyRealModularity.H.v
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
