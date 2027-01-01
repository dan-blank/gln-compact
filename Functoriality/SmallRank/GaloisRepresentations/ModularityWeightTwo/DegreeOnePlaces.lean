import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Defs
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.AuxiliaryFields
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ChebotarevDegreeOne
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.PairingOfInductions
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.QuadraticExtensionPlaces
import Functoriality.SmallRank.Analysis.IntegralTransforms.GammaVerticalStrips
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke UC)
open PolarisedDeformation (pt Sph HasIwahoriFixedVector UnramifiedWithFrobeniusCharpoly Big Lrg c1)
open AutomorphicTensorProduct (Isob CF cf satI WBC IsWeakAutomorphicInduction)
open BaseChangeAndInduction (ipI)
open GaloisComparison (qq)
noncomputable section
namespace TotallyRealModularity.TwoFieldGluing
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] {R : Rep 2 (Ol l)} {ι : Ql l ≃+* ℂ}

def sR (ι : Ql l ≃+* ℂ) (F : Fld) [NumberField F] (R : Rep 2 (Ol l)) (v : Pl F) : Multiset ℂ :=
  ((gen R (Classical.epsilon (IsFrob F (WeilDeligneTheory.ptV F v).P))⁻¹).val.charpoly.map ι.toRingHom).roots.map
    fun z => z / ((√(q v) : ℝ) : ℂ)

lemma hs_roots {Q : ℕ} (hQ : 0 < Q) {f : ℂ[X]} (hf : f.Monic) :
    hs Q (f.roots.map fun z => z / ((√Q : ℝ) : ℂ)) = f := by
  have s0 := ModularityQuadraticParameters.sqrt_ne hQ
  have e := (IsAlgClosed.splits f).eq_prod_roots_of_monic hf
  have c : ((fun α : ℂ => X - C (((√Q : ℝ) : ℂ) * α)) ∘ fun z : ℂ => z / ((√Q : ℝ) : ℂ)) = fun z => X - C z :=
    funext fun z => by simp only [Function.comp]; rw [mul_div_cancel₀ z s0]
  rw [hs, Multiset.map_map, c]
  exact e.symm

theorem charpoly_frobenius_eq_of_same_place (hR : IsHom (Gal F) R) {P Q : Ideal Zb} (hQ : Q.IsMaximal) (s : Same F P Q) (u : Unram F Q R) {φ ψ : G}
    (hφ : IsFrob F P φ) (hψ : IsFrob F Q ψ) : (gen R φ⁻¹).val.charpoly = (gen R ψ⁻¹).val.charpoly := by
  obtain ⟨x, hx, rfl⟩ := s
  have := hQ
  have f' : IsFrob F (x • P) (x * φ * x⁻¹) := by simpa using ClassFieldsTheory.A.frob_conj hφ (inv_mem hx)
  have i := ClassFieldsTheory.A.frob_eq f' hψ
  have hA := UnitarySimilitudeShimura.FromSplitPrimes.hom_gen hR
  have m : x * φ * x⁻¹ ∈ Gal F := f'.1
  have ri : gen R ((x * φ * x⁻¹)⁻¹ * ψ) = 1 := by
    have := u _ (Subgroup.mem_inf.2 ⟨i, mul_mem (inv_mem m) hψ.1⟩)
    show Matrix.GeneralLinearGroup.map _ _ = 1
    rw [this, map_one]
  have e : gen R ψ = gen R (x * φ * x⁻¹) := by
    have : ψ = (x * φ * x⁻¹) * ((x * φ * x⁻¹)⁻¹ * ψ) := by group
    rw [this, hA _ m _ (mul_mem (inv_mem m) hψ.1), ri, mul_one]
  have e2 : gen R ψ⁻¹ = gen R x * gen R φ⁻¹ * (gen R x)⁻¹ := by
    rw [hA.inv hψ.1, e, hA _ (mul_mem hx hφ.1) _ (inv_mem hx), hA _ hx _ hφ.1, hA.inv hx, hA.inv hφ.1]
    group
  rw [e2, Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj]

theorem fr_sR (hR : IsHom (Gal F) R) {P : Ideal Zb} (hP : P.IsMaximal) (u : Unram F P R) :
    UnramifiedWithFrobeniusCharpoly ι F P R (hs (qq F P) (sR ι F R (pl F P hP))) := by
  refine ⟨u, fun φ hφ => ?_⟩
  have hQ := (WeilDeligneTheory.ptV F (pl F P hP)).max
  have := hQ
  have sm : Same F (WeilDeligneTheory.ptV F (pl F P hP)).P P :=
    (Se.place_eq_iff_same hQ hP).1 (IsDedekindDomain.HeightOneSpectrum.ext (WeilDeligneTheory.ptV F (pl F P hP)).ov)
  have f0 : IsFrob F (WeilDeligneTheory.ptV F (pl F P hP)).P (Classical.epsilon (IsFrob F (WeilDeligneTheory.ptV F (pl F P hP)).P)) :=
    Classical.epsilon_spec (WeilDeligneTheory.ex_frob F _)
  rw [sR, ModularityQuadraticParameters.q_pl_eq_qq, charpoly_frobenius_eq_of_same_place hR hP sm u f0 hφ]
  exact (hs_roots (ModularityQuadraticParameters.residueNorm_pos P hP) ((Matrix.charpoly_monic _).map _)).symm

theorem prod_one' (det : ∀ g ∈ Gal F, eps l g * (gen R g).val.det = 1) {P : Ideal Zb} {φ : G} (hP : P.IsMaximal)
    (hl : (l : Zb) ∉ P) (h : IsFrob F P φ) {s : Multiset ℂ} (c : s.card = 2)
    (e : (gen R φ⁻¹).val.charpoly.map ι.toRingHom = hs (qq F P) s) : s.prod = 1 := by
  obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.1 c
  have d := det _ (inv_mem h.1)
  have e1 := LocalLiftingRing.B.eps_mul (l := l) φ φ⁻¹
  rw [mul_inv_cancel, LocalLiftingRing.B.eps_one, LocalLiftingRing.B.eps_frob hP hl h] at e1
  have d' : (gen R φ⁻¹).val.det = qq F P := by linear_combination (qq F P : Ql l) * d + (gen R φ⁻¹).val.det * e1
  have := congrArg (coeff · 0) e
  have sq : ((√(qq F P) : ℝ) : ℂ) * (√(qq F P) : ℝ) = qq F P := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg _)
  have q0 : (qq F P : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans (WeilDeligneTheory.one_lt_residueCard₁₃ F P)).ne'
  simp [Matrix.charpoly_fin_two, d', hs] at this
  refine mul_left_cancel₀ q0 ?_
  simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton]
  linear_combination -this - a * b * sq

end TotallyRealModularity.TwoFieldGluing
end
end
