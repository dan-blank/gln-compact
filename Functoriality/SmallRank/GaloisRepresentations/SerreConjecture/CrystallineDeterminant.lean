import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.PotentiallyCrystallineLift
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.OrdinaryRepresentations
import Functoriality.SmallRank.GaloisRepresentations.RankOne.DeterminantNormalisations
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.KummerClasses
import Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
import Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime
import Functoriality.SmallRank.EllipticCurves.GaloisImage.TeichmullerSection
import Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField PadicHodge PH
noncomputable section
namespace TotallyRealModularity.H.i
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
open PadicHodge.Z PadicHodge.G PadicHodge.W PadicHodge.TriangularMinors Polynomial Matrix in
theorem crystalline_weight_zero_unramified {H : Subgroup (PadicHodge.Γ p)} {ρ : LRep p 1} (hc : Crys H ρ) (hT : ∀ γ, HasHT H ρ γ {0}) {g : PadicHodge.Γ p} (hH : g ∈ H)
    (hg : Deg g 0 0) : (ρ g).val 0 0 = 1 := by
  obtain ⟨W, h6⟩ := IsAdmissibleOver.map (σ := fun g => algClosureTensorMap (σB g)) (σ' := fun g => algClosureTensorMap (σT _ g)) (coeffTensorMap _ (βT ℤ_[p]))
    (fun g => cmap_tmap_eq_tmap_cmap (βT_σ g)) hc.2
  have h1 : ∀ g ∈ H, acT σX ρ g (GeneralLinearGroup.map (C : TT p →+* (TT p)[X]) W).val =
      (GeneralLinearGroup.map (C : TT p →+* (TT p)[X]) W).val := fun g hg => by
    have := congrArg (·.map C) (h6 g hg)
    simp only [acT, Matrix.map_mul, Matrix.map_map, Function.comp_def, ← σX_C] at this
    exact this
  obtain ⟨χ, X, a, b⟩ := ord_core (n := 0) hc.1 hc.1.1 le_rfl (by simpa using hT)
    (GeneralLinearGroup.map (C : TT p →+* (TT p)[X]) W) h1 (fun g hg _ => h1 g hg)
    (Matrix.ext fun i j => by
      fin_cases i; fin_cases j
      simp [NilpotentJordanBlock, Matrix.mul_apply])
  have e := (b g hH).2 0
  rw [a g hH hg] at e
  rw [← TotallyRealModularity.FontaineLaffaille.o.cj1 X, e]; simp
section
variable {l : ℕ} [Fact l.Prime]
def conjEmbedding (γ : PadicHodge.Γ l) (j : Qb →+* Ql l) : Qb →+* Ql l := (γ : Ql l →+* Ql l).comp j
theorem induces_conjEmbedding {j : Qb →+* Ql l} {P : Ideal Zb} (γ : PadicHodge.Γ l) (h : Ind j P) : Ind (conjEmbedding γ j) P := fun x => by
  rw [h x]; simp [conjEmbedding, norm_gal]
theorem res_conjEmbedding (j : Qb →+* Ql l) (γ g : PadicHodge.Γ l) : res (conjEmbedding γ j) g = res j (γ⁻¹ * g * γ) := by
  ext x
  apply j.injective
  apply γ.injective
  have := res_spec (conjEmbedding γ j) g x
  simp only [conjEmbedding, RingHom.comp_apply] at this
  simp only [RingHom.coe_coe] at this
  refine this.trans ?_
  rw [res_spec]
  simp [AlgEquiv.mul_apply]
theorem ht_at {n : ℕ} {j : Qb →+* Ql l} {k : Fld} {P : Ideal Zb} {σ : Rep n (Ol l)} {γ : PadicHodge.Γ l}
    (o : IsOpen (localGaloisComap (l := l) (conjEmbedding γ j) k P : Set (PadicHodge.Γ l))) {M} (d : IsHodgeTateLocal (localGaloisComap j k P) (localPullbackRep j σ)) (h : HasHT (localGaloisComap (conjEmbedding γ j) k P) (localPullbackRep (conjEmbedding γ j) σ) 1 M) :
    HasHT (localGaloisComap j k P) (localPullbackRep j σ) γ M := by
  have := ((local_admissibility_laws l).res n (localGaloisComap j k P) (localGaloisComap (conjEmbedding γ j) k P) (localPullbackRep j σ) (localPullbackRep (conjEmbedding γ j) σ) 1 γ o (fun g hg => by
    simpa [localGaloisComap, res_conjEmbedding] using hg) (fun g _ => by simp [localPullbackRep, res_conjEmbedding])).2.2.2.1 d
  simpa using (this.2 1 M).2 h
end
end TotallyRealModularity.H.i
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField PadicHodge PH WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A LocalCoefficients.Gal
noncomputable section
namespace TotallyRealModularity.H.i
variable {l : ℕ} [Fact l.Prime]
def rk (k : Type) [Field k] [Algebra k Qb] (j : Qb →+* Ql l) : k →+* Ql l := j.comp (algebraMap k Qb)
end TotallyRealModularity.H.i
end
end
section
open scoped Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing LocalLiftingRing.B PadicHodge PH
noncomputable section
namespace TotallyRealModularity.H.i
variable {l : ℕ} [Fact l.Prime]
theorem mono {a b a' b' : kl l} (hab : a ≠ b) {m : GL (Fin 2) (kl l)}
    (h : m.val * !![a, 0; 0, b] = !![a', 0; 0, b'] * m.val) :
    (m.val 0 1 = 0 ∧ m.val 1 0 = 0) ∨ (m.val 0 0 = 0 ∧ m.val 1 1 = 0) := by
  have d : m.val 0 0 * m.val 1 1 - m.val 0 1 * m.val 1 0 ≠ 0 := by
    have := m.det_ne_zero
    rwa [Matrix.det_fin_two] at this
  have e := fun i j => congrFun (congrFun h i) j
  have h00 : m.val 0 0 * a = a' * m.val 0 0 := by simpa [Matrix.mul_apply, Fin.sum_univ_two] using e 0 0
  have h01 : m.val 0 1 * b = a' * m.val 0 1 := by simpa [Matrix.mul_apply, Fin.sum_univ_two] using e 0 1
  have h10 : m.val 1 0 * a = b' * m.val 1 0 := by simpa [Matrix.mul_apply, Fin.sum_univ_two] using e 1 0
  have h11 : m.val 1 1 * b = b' * m.val 1 1 := by simpa [Matrix.mul_apply, Fin.sum_univ_two] using e 1 1
  by_cases c : m.val 0 1 = 0
  · left
    refine ⟨c, ?_⟩
    rw [c, zero_mul, sub_zero] at d
    have n0 := left_ne_zero_of_mul d
    have n1 := right_ne_zero_of_mul d
    have e1 : b' = b := by
      have : m.val 1 1 * (b - b') = 0 := by linear_combination h11
      have := (mul_eq_zero.1 this).resolve_left n1
      linear_combination -this
    have : m.val 1 0 * (a - b) = 0 := by rw [e1] at h10; linear_combination h10
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hab)
  · right
    have e1 : a' = b := by
      have : m.val 0 1 * (b - a') = 0 := by linear_combination h01
      have := (mul_eq_zero.1 this).resolve_left c
      linear_combination -this
    have n0 : m.val 0 0 = 0 := by
      have : m.val 0 0 * (a - b) = 0 := by rw [e1] at h00; linear_combination h00
      exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hab)
    refine ⟨n0, ?_⟩
    rw [n0, zero_mul, zero_sub, neg_ne_zero] at d
    have n1 := right_ne_zero_of_mul d
    have e2 : b' = a := by
      have : m.val 1 0 * (a - b') = 0 := by linear_combination h10
      have := (mul_eq_zero.1 this).resolve_left n1
      linear_combination -this
    have : m.val 1 1 * (b - a) = 0 := by rw [e2] at h11; linear_combination h11
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hab.symm)
end TotallyRealModularity.H.i
end
end
section
open scoped Matrix Pointwise Topology Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing
open EllipticTateModule.TeichmullerQuadraticTwisting (dg ad diag_mul_diag dg_mul_ad_eq_ad antidiag_mul_diag ad_ad)
noncomputable section
namespace TotallyRealModularity.H.i
variable {l : ℕ} [Fact l.Prime]
local instance : CharP (kl l) l := AutomorphicRepresentationsGL.LB.char_kl
end TotallyRealModularity.H.i
end
end
