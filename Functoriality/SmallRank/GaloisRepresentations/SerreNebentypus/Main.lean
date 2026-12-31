import Functoriality.SmallRank.GaloisRepresentations.SerreNebentypus.Deformations
import Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.Adequacy
import Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.BigImage
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.SphericalVector
import Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.SphericalComponents
import Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
import Functoriality.SmallRank.AutomorphicForms.LocalComponents.RealStandardModules
import Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.UnramifiedField
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.SmoothingAverages
import Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.CyclicDescent
import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.SphericalAtResidualPrime
import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.PotentialModularity
import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.TracesAndEigenvalues
import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.EqualTracesConjugate
import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.SolubleTower
import Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.SL2Perfect
import Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizedPairs
import Functoriality.SmallRank.ClassFieldTheory.Reciprocity.ArtinReciprocity
import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Main
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.Main
import Functoriality.SmallRank.GaloisRepresentations.SerreNebentypus.CharacteristicZeroLift
import Functoriality.SmallRank.GaloisRepresentations.SerreNebentypus.UnramifiedTwist
import Functoriality.SmallRank.GaloisRepresentations.SerreNebentypus.Finiteness
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.FlatReductionShapes
import Functoriality.SmallRank.GaloisRepresentations.SerreNebentypus.TeichmullerLift
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.HilbertNinety
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.UnitClasses
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.OrdinaryLiftDeterminant
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.FlatRepresentations
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.LevelTwoDeterminant
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.B TameTaylorWilesSystems.TameRingComponents IsLocalRing TotallyRealModularity.Kb
open EllipticTateModule (IsOpenKernelHom)
open scoped commutatorElement
noncomputable section
namespace TotallyRealModularity.NebentypusAwayFromL
variable {l : ℕ} [Fact l.Prime]

lemma det_ne_zero_zmod (g : GL (Fin 2) (ZMod l)) : g.val.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero

lemma tri_of {h : GL (Fin 2) (ZMod l)} {b : ZMod l} (b0 : b ≠ 0) (z : (h * Up 1 1 b * h⁻¹).val 1 0 = 0) :
    h.val 1 0 = 0 := by
  have e := congrArg (fun u => u.val 1 1) (inv_mul_cancel_right (h * Up 1 1 b) h)
  have e' := congrArg (fun u => u.val 1 0) (inv_mul_cancel_right (h * Up 1 1 b) h)
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, z] at e e'
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e e'
  by_contra c
  rw [mul_left_eq_self₀, or_iff_left c] at e'
  simp [e', c, b0] at e

lemma grp' (hl : 5 ≤ l) {p : ℕ} (c : l.Coprime p) (H : Subgroup (GL (Fin 2) (ZMod l)))
    (com : ∀ g ∈ H, ∀ h ∈ H, ∃ j, (g * h * g⁻¹ * h⁻¹) ^ p ^ j = 1)
    {b : ZMod l} (b0 : b ≠ 0) (hb : Up 1 1 b ∈ H) : ∀ h ∈ H, h.val 1 0 = 0 ∧ h.val 0 0 = h.val 1 1 := by
  have G1 := grp hl c (H ⊓ SLTwoPerfect.Sg l) (fun h m => SLTwoPerfect.mem_SL2Subgroup.1 m.2)
    (fun g m h m' => com g m.1 h m'.1) b0 ⟨hb, SLTwoPerfect.mem_SL2Subgroup.2 (by simp [Matrix.det_fin_two])⟩
  intro h m
  have km : h * Up 1 1 b * h⁻¹ ∈ H := mul_mem (mul_mem m hb) (inv_mem m)
  have z : h.val 1 0 = 0 := tri_of b0 (G1 _ (Subgroup.mem_inf.2 ⟨km, SLTwoPerfect.mem_SL2Subgroup.2 (by
    rw [Units.val_mul, Units.val_mul, Matrix.det_units_conj]; simp [Matrix.det_fin_two])⟩)).1
  refine ⟨z, ?_⟩
  have d := det_ne_zero_zmod h
  rw [Matrix.det_fin_two, z, mul_zero, sub_zero] at d
  have d1 := right_ne_zero_of_mul d
  obtain ⟨j, hj⟩ := com h m _ hb
  rw [upperTriangular_conj_scalarUnipotent z (y := h.val 0 0 * b * (h.val 1 1)⁻¹) (by field_simp), U_div] at hj
  have := sub_eq_zero.1 (eq_zero_of_unipotent_pow_eq_one c hj)
  field_simp at this
  exact this

variable {F : Fld} {P : Ideal Zb} {s : Rep 2 (ZMod l)}

lemma core' (hl : 5 ≤ l) (K : TameTaylorWilesSystems.Away l F P) (hs : IsOpenKernelHom (loc F P) s) {τ : G} (hτ : τ ∈ Ine P ⊓ Gal F) {b : ZMod l}
    (b0 : b ≠ 0) (hb : s τ = Up 1 1 b) : ∀ g ∈ loc F P,
      (s g).val 1 0 = 0 ∧ eb l g * (s g).val 1 1 = (s g).val 0 0 := by
  have := K.2.1
  have := K.1
  classical
  obtain ⟨p, hp, hpP⟩ := exists_prime_under P
  obtain ⟨h, N, fN, hN⟩ := id hs
  have rel : ∀ g ∈ loc F P, ∀ a : ℕ, (∀ x : Zb, g • x - x ^ a ∈ P) → ∀ σ ∈ Ine P ⊓ Gal F,
      ∃ j, (s g * s σ * (s g)⁻¹ * (s σ ^ a)⁻¹) ^ p ^ j = 1 := fun g hg a ha σ hσ => by
    obtain ⟨j, hj⟩ := (tm p P N hp K.2.1 hpP fN).1 g a hg.1 ha σ hσ.1
    have m0 := ile hσ
    have m1 := mul_mem (mul_mem hg m0) (inv_mem hg)
    have m2 := inv_mem (pow_mem m0 a)
    have := hN _ ⟨pow_mem (mul_mem m1 m2) _, hj⟩
    rw [h.pow (mul_mem m1 m2), h _ m1 _ m2, AutomorphyLiftingStatement.IsHom.inv h (pow_mem m0 a), h.pow m0,
      h _ (mul_mem hg m0) _ (inv_mem hg), h _ hg _ m0, AutomorphyLiftingStatement.IsHom.inv h hg] at this
    exact ⟨j, this⟩
  let H : Subgroup (GL (Fin 2) (ZMod l)) :=
    { carrier := s '' (Ine P ⊓ Gal F : Subgroup G)
      mul_mem' := by rintro _ _ ⟨a, x, rfl⟩ ⟨b, y, rfl⟩; exact ⟨_, mul_mem x y, h _ (ile x) _ (ile y)⟩
      one_mem' := ⟨1, one_mem _, AutomorphyLiftingStatement.IsHom.one h⟩
      inv_mem' := by rintro _ ⟨a, x, rfl⟩; exact ⟨_, inv_mem x, AutomorphyLiftingStatement.IsHom.inv h (ile x)⟩ }
  have c := cop_l K.2.2 hp hpP
  have G1 := grp' hl c H
    (by rintro _ ⟨a, x, rfl⟩ _ ⟨b, y, rfl⟩
        simpa using rel a (ile x) 1 (fun z => by simpa using x.1 z) b y) b0 ⟨τ, hτ, hb⟩
  have tri : ∀ g ∈ loc F P, (s g).val 1 0 = 0 := fun g hg => by
    have := (G1 _ ⟨_, cI hg hτ, rfl⟩).1
    rw [h _ (mul_mem hg (ile hτ)) _ (inv_mem hg), h _ hg _ (ile hτ), AutomorphyLiftingStatement.IsHom.inv h hg, hb] at this
    exact tri_of b0 this
  have dd : ∀ g ∈ loc F P, (s g).val 0 0 * (s g).val 1 1 ≠ 0 := fun g hg => by
    have := det_ne_zero_zmod (s g)
    rwa [Matrix.det_fin_two, tri g hg, mul_zero, sub_zero] at this
  have n0 : ∀ g ∈ loc F P, (s g).val 0 0 ≠ 0 := fun g hg => left_ne_zero_of_mul (dd g hg)
  have n1 : ∀ g ∈ loc F P, (s g).val 1 1 ≠ 0 := fun g hg => right_ne_zero_of_mul (dd g hg)
  have m0 : IsHom (loc F P) fun g => (s g).val 0 0 := fun x hx y hy => by
    simp [h x hx y hy, Matrix.mul_apply, Fin.sum_univ_two, tri y hy]
  have m1 : IsHom (loc F P) fun g => (s g).val 1 1 := fun x hx y hy => by
    simp [h x hx y hy, Matrix.mul_apply, Fin.sum_univ_two, tri x hx]
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob F P
  have f1 := B.frob_loc K.1 K.2.1 hφ
  let f : G → (ZMod l)ˣ := fun g => if z : g ∈ loc F P then Units.mk0 _ (n0 g z) else 1
  let f' : G → (ZMod l)ˣ := fun g => if z : g ∈ loc F P then modCyclotomicCharacter l g * Units.mk0 _ (n1 g z) else 1
  have fc := fd_cyc (n := l) (Fact.out : l.Prime).pos
  have e := det_eq K.1 K.2.1 hφ (f := f) (f' := f')
    (fun x hx y hy => Units.ext (by simp [f, hx, hy, mul_mem hx hy, m0 x hx y hy]))
    (fun x hx y hy => Units.ext (by
      simp [f', hx, hy, mul_mem hx hy, m1 x hx y hy]; ring))
    ⟨N, fN, fun g a b => Units.ext (by simp [f, a, hN g ⟨a, b⟩])⟩
    ⟨N ⊔ cyc l, fd_sup fN fc, fun g a b => Units.ext (by
      have b' := mem_Gal_sup.1 b
      have := SLTwoPerfect.eb_eq_one_of_mem_Gal_cyc (l := l) b'.2
      simp only [f', a, dif_pos]
      simp [hN g ⟨a, b'.1⟩, ← SLTwoPerfect.eb_eq_modCyclotomicCharacter, this])⟩ (Units.ext ?_)
    (fun σ a => Units.ext (by
      have a' := ile a
      simp only [f, f', a', dif_pos]
      simp [← SLTwoPerfect.eb_eq_modCyclotomicCharacter, eb_eq_one_of_Away_of_mem_Ine K a, (G1 _ ⟨σ, a, rfl⟩).2]))
  · intro g hg
    have := congrArg Units.val (e g hg)
    simp only [f, f', hg, dif_pos] at this
    simpa [← SLTwoPerfect.eb_eq_modCyclotomicCharacter] using ⟨tri g hg, this.symm⟩
  · obtain ⟨j, hj⟩ := rel φ f1 _ hφ.2 τ hτ
    have a1 := n1 φ f1
    rw [hb, upperTriangular_conj_scalarUnipotent (tri φ f1) (y := (s φ).val 0 0 * b * ((s φ).val 1 1)⁻¹) (by field_simp), U_pow, U_div] at hj
    have e1 := eq_zero_of_unipotent_pow_eq_one c hj
    have e3 : eb l φ = (GaloisComparison.qq F P : ZMod l) := by rw [eb_eq_toZMod_epsH, WeilDeligneTheory.padicCyclotomicCharacter_frobenius₂ K.2.2 hφ]; simp
    simp only [f, f', f1, dif_pos]
    simp only [Units.val_mk0, Units.val_mul, ← SLTwoPerfect.eb_eq_modCyclotomicCharacter, e3, GaloisComparison.qq]
    field_simp at e1
    exact mul_left_cancel₀ b0 (by linear_combination e1)

theorem nebentypusInertiaDichotomy_proof : SerreNebentypus.T.NebentypusInertiaDichotomy := by
  intro l _ F P s hl K hs
  classical
  by_cases c : ∀ g ∈ Ine P ⊓ Gal F, ¬ l ∣ orderOf (s g)
  · refine .inl ⟨∏ x : GL (Fin 2) (ZMod l) with ¬ l ∣ orderOf x, orderOf x, ?_, fun g hg => ?_⟩
    · rw [(Fact.out : l.Prime).prime.dvd_finsetProd_iff]; simp
    · exact orderOf_dvd_iff_pow_eq_one.1 (Finset.dvd_prod_of_mem _ (by simpa using c g hg))
  push Not at c
  obtain ⟨g, hg, n, hn⟩ := c
  have o0 := (orderOf_pos (s g)).ne'
  have n0 : n ≠ 0 := by rintro rfl; simp at hn; exact o0 (by simpa using hn)
  obtain ⟨X, b, b0, hb⟩ := unip (u := s g ^ n) (by rw [← pow_mul, mul_comm, ← hn, pow_orderOf_eq_one])
    (pow_ne_one_of_lt_orderOf n0 (by rw [hn]; nlinarith [Nat.pos_of_ne_zero n0]))
  rw [← hs.1.pow (ile hg)] at hb
  have e := core' (s := cj X s) hl K ⟨fun x hx y hy => by simp [cj, hs.1 x hx y hy, mul_assoc],
    hs.2.imp fun _ h => ⟨h.1, fun g hg => by simp [cj, h.2 g hg]⟩⟩ (pow_mem hg n) b0 hb
  exact .inr ⟨X, e, _, pow_mem hg n, by rw [hb]; simp, by rw [hb]; simpa using b0⟩

theorem fw : SerreNebentypus.T.NebentypusFieldStatement := by
  intro l _ w F r hl tr un nb res
  obtain ⟨hw, N, fN, hN⟩ := nb.tch.fz
  have fF := tr.1
  let wK : Gal F →* ℤ_[l]ˣ := MonoidHom.mk' (fun g => w g) fun a b => hw a a.2 b b.2
  let rK : Gal F →* GL (Fin 2) (ZMod l) := MonoidHom.mk' (fun g => r g) fun a b => res.fz.1 a a.2 b b.2
  let H : Subgroup G := wK.ker.map (Gal F).subtype
  have mH : ∀ g, g ∈ H ↔ g ∈ Gal F ∧ w g = 1 := fun g => ⟨by
    rintro ⟨x, hx, rfl⟩; exact ⟨x.2, hx⟩, fun h => ⟨⟨g, h.1⟩, h.2, rfl⟩⟩
  have fS := fd_sup fF fN
  obtain ⟨F₀, f0, e0⟩ := SLTwoPerfect.fix (L := F ⊔ N) H fun g hg => by
    have := mem_Gal_sup.1 hg
    exact (mH g).2 ⟨this.1, hN g ⟨this.1, this.2⟩⟩
  have m0 : ∀ g, g ∈ Gal F₀ ↔ g ∈ Gal F ∧ w g = 1 := fun g => by rw [e0, mH]
  have HF : Gal F₀ ≤ Gal F := fun g hg => ((m0 g).1 hg).1
  have ek : (Gal F₀).subgroupOf (Gal F) = wK.ker := by
    ext x; rw [Subgroup.mem_subgroupOf, m0]; exact ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩
  have com : ∀ x y : Gal F, ⁅x, y⁆ ∈ wK.ker := fun x y => by
    rw [MonoidHom.mem_ker, map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.2 (mul_comm _ _)
  have nm : ((Gal F₀).subgroupOf (Gal F)).Normal := ek ▸ wK.normal_ker
  have key : derivedSeries (Gal F) 1 ≤ (Gal F₀).subgroupOf (Gal F) := by
    rw [ek, derivedSeries_succ]
    exact Subgroup.commutator_le.2 fun a _ b _ => com a b
  refine ⟨F₀, ⟨SLTwoPerfect.gal_le HF, f0, nm, SLTwoPerfect.sol_of _ key⟩, SLTwoPerfect.tr_of f0 fun c cc => (m0 c).2
      ⟨SLTwoPerfect.cc_mem tr cc, nb.even c (SLTwoPerfect.cc_mem tr cc) cc⟩, fun P hP hl' g hg => (m0 g).2
      ⟨un P hP hl' hg, nb.unr P hP hl' g ⟨hg, un P hP hl' hg⟩⟩, fun g hg => ((m0 g).1 hg).2,
      ⟨fun a ha b hb => res.fz.1 a (HF ha) b (HF hb), ?_⟩, fun g hg => ?_, fun t ht => ?_⟩
  · obtain ⟨M, fM, hM⟩ := res.fz.2
    exact ⟨M, fM, fun g hg => hM g ⟨HF hg.1, hg.2⟩⟩
  · rw [res.det g (HF hg), SerreNebentypus.eZ, ((m0 g).1 hg).2]; simp
  · have le : SLTwoPerfect.Sg l ≤ wK.ker.map rK := (SLTwoPerfect.perf hl).trans (Subgroup.commutator_le.2 fun a ha b hb => by
      obtain ⟨x, hx, rfl⟩ := res.full a (SLTwoPerfect.mem_SL2Subgroup.1 ha)
      obtain ⟨y, hy, rfl⟩ := res.full b (SLTwoPerfect.mem_SL2Subgroup.1 hb)
      exact ⟨_, com ⟨x, hx⟩ ⟨y, hy⟩, map_commutatorElement rK _ _⟩)
    obtain ⟨x, hx, rfl⟩ := le (SLTwoPerfect.mem_SL2Subgroup.2 ht)
    exact ⟨x, (m0 _).2 ⟨x.2, hx⟩, rfl⟩
end TotallyRealModularity.NebentypusAwayFromL
end
end
section

namespace TotallyRealModularity.SerreNebentypus
theorem nebentypusInertiaDichotomy_holds : T.NebentypusInertiaDichotomy := NebentypusAwayFromL.nebentypusInertiaDichotomy_proof
theorem locBOf : T.LocBOf := NebentypusAwayFromL.locBOf
theorem fw : T.NebentypusFieldStatement := NebentypusAwayFromL.fw
end TotallyRealModularity.SerreNebentypus
end
section
open scoped Classical
open NumberField IsDedekindDomain Matrix Complex
open NumberField.InfinitePlace.Completion
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.NebentypusAutomorphicForms
open AutomorphicRepresentationsGL hiding IsCusp
open AutomorphicRepresentationsGL.Loc
variable {F : Type} [Field F] [NumberField F]

theorem realCharacter_half_mul_neg_half (e : ℕ) (y : ℝˣ) : chR (1 + 1 + e) (1 / 2) y * chR e (-1 / 2) y = 1 := by
  have h0 : (y : ℝ) ≠ 0 := y.ne_zero
  have a0 : ((|(y : ℝ)| : ℝ) : ℂ) ≠ 0 := by simp [h0]
  have s2 : ((SignType.sign (y : ℝ) : ℝ) : ℂ) ^ 2 = 1 := by
    rcases h0.lt_or_gt with p | p
    · simp [sign_neg p]
    · simp [sign_pos p]
  have c : ((|(y : ℝ)| : ℝ) : ℂ) ^ (1 / 2 : ℂ) * ((|(y : ℝ)| : ℝ) : ℂ) ^ (-1 / 2 : ℂ) = 1 := by
    rw [← Complex.cpow_add _ _ a0, show (1 / 2 : ℂ) + -1 / 2 = 0 by ring, Complex.cpow_zero]
  simp only [chR]
  have e2 : ((SignType.sign (y : ℝ) : ℝ) : ℂ) ^ (1 + 1 + e) * ((SignType.sign (y : ℝ) : ℝ) : ℂ) ^ e = 1 := by
    rw [← pow_add, show 1 + 1 + e + e = 2 * (1 + e) by ring, pow_mul, s2, one_pow]
  linear_combination ((|(y : ℝ)| : ℝ) : ℂ) ^ (1 / 2 : ℂ) * ((|(y : ℝ)| : ℝ) : ℂ) ^ (-1 / 2 : ℂ) * e2 + c

theorem re_one {π : Cusp F (Fin 2)} (hW : QuaternionJacquetLanglands.IsWeightTwo π) {ω : Hecke F} (hω : π.IsCC ω) (w : RP F) (y : ℝˣ) :
    (ω.re w y : ℂ) = 1 := by
  have hp : HasRealParameter (jR w) π.1 {(.inr (1, 0), 0)} := (LocalHarmonicAnalysis.parR_iff π w _).2 (hW.2 w).symm
  obtain ⟨β, a, ε, a0, -, ha, hM⟩ := hp
  obtain ⟨i, hi⟩ : ∃ i, β.blk 0 = i := ⟨_, rfl⟩
  have ai : a i = (.inr (1, 0), 0) := by
    have : a i ∈ Finset.univ.val.map a := Multiset.mem_map_of_mem _ (Finset.mem_univ i)
    rw [← ha] at this
    simpa using this
  have c2 : Fintype.card (β.B i) = 2 := by
    rw [a0 i, ai]; rfl
  obtain ⟨x, z, h1, h2⟩ := AutomorphicRepresentationsGL.Loc.two c2
  have b1 : β.blk 1 = i := by
    have x0 : x.1 = 0 := by omega
    have z1 : z.1 = 1 := by omega
    rw [← z1]; exact z.2
  have s0 : realInducingCharacter β a ε 0 = chR (1 + 1 + ε i) (1 / 2) := by
    have : ∃ b, (0 : Fin 2) < b ∧ β.blk b = i := ⟨1, by decide, b1⟩
    rw [realInducingCharacter, hi, ai]
    dsimp only
    rw [if_pos this]
    congr 1
    simp
  have s1 : realInducingCharacter β a ε 1 = chR (ε i) (-1 / 2) := by
    have : ¬ ∃ b, (1 : Fin 2) < b ∧ β.blk b = i := by
      rintro ⟨b, hb, -⟩; omega
    rw [realInducingCharacter, b1, ai]
    dsimp only
    rw [if_neg this]
    congr 1
    simp; ring
  obtain ⟨p, q⟩ := BaseChangeAndInduction.ThetaCharacterExistence.ccn (χ := realInducingCharacter β a ε) (1 : ℝ →* ℂ) contDiffOn_const (fun y => by
      rw [Fin.prod_univ_two, s0, s1, realCharacter_half_mul_neg_half]; rfl) ((Units.coeHom ℂ).comp (ω.re w)) (fun φ hφ z g => by
      rw [jR_scalar_eq_scA_detA, ← AutomorphicRepresentationsGL.adelicScalar_comm, hω φ hφ, hecke_det_realInclusion]; rfl)
    ⟨_, Submodule.span_mono (fun _ h => h.1), AutomorphicRepresentationsGL.CM.isLieKModule_realStandardModule β a ε, hM⟩
  have pos : ∀ y : ℝˣ, 0 < (y : ℝ) → (ω.re w y : ℂ) = 1 := fun y h =>
    p (Real.log y) y (by rw [← Real.exp_eq_exp_ℝ, Real.exp_log h])
  rcases y.ne_zero.lt_or_gt with h | h
  · have e : y = -1 * -y := by simp
    rw [e, map_mul, Units.val_mul, pos (-y) (by simpa using h)]
    simpa using q
  · exact pos y h
theorem sc_fix {π : Cusp F (Fin 2)} (hW : QuaternionJacquetLanglands.IsWeightTwo π) {ψ : GA F (Fin 2) → ℂ} (hψ : ψ ∈ π.1) (w : RP F) (t : ℝˣ)
    (g : GA F (Fin 2)) : ψ (g * jR w (GT.diag t t)) = ψ g := by
  obtain ⟨ω, hω⟩ := π.exists_cc
  have d : (GT.diag t t : GL (Fin 2) ℝ) = GeneralLinearGroup.scalar (Fin 2) t := Units.ext (by
    ext a b; fin_cases a <;> fin_cases b <;> simp [GT.diag, GeneralLinearGroup.scalar])
  rw [d, jR_scalar_eq_scA_detA, ← AutomorphicRepresentationsGL.adelicScalar_comm, hω ψ hψ, hecke_det_realInclusion, re_one hW hω w t, one_mul]
theorem up0 : SerreNebentypus.T.WeightTwoCasimirZeroFormExists := by
  intro F _ _ _ π hW
  have hU := hW.1
  obtain ⟨e, hE⟩ := GT.isoA F
  have hE' : RamanujanSelberg.IsAdelicModelComparison (n := 2) e := hE
  obtain ⟨ψ, hψ, h0, hk⟩ := RamanujanSelberg.upV F 2 π
  have hcb := GT.bdd F π hU ψ hψ h0
  obtain ⟨-, hjF, hjR, -, -⟩ := GT.isoB F e hE
  refine ⟨fun g => ψ (e g), ⟨GT.isoD GT.isoB GT.sanDom F e ψ hE hcb, ?_⟩, Up.lev_open hE hψ, ?_⟩
  · intro w hw
    obtain ⟨τ, rfl⟩ : ∃ τ, w = InfinitePlace.mk τ := ⟨w.embedding, (InfinitePlace.mk_embedding w).symm⟩
    have hI := (RamanujanSelberg.infE RamanujanSelberg.isoB F 2 e ψ τ _ hE').2 (RamanujanSelberg.fin_inf F 2 π ψ hψ τ)
    rw [Up.inf_wt π hW τ hw] at hI
    have h1 := hI.1 (ringEquivRealOfIsReal hw)
    refine ⟨h1.2.1, Up.casimir_eq_zero_of_infinitesimalCharacter _ h1, fun t g => ?_⟩
    show ψ (e (g * _)) = ψ (e g)
    rw [map_mul, hjR ⟨_, hw⟩]
    exact NebentypusAutomorphicForms.sc_fix hW hψ.1 ⟨_, hw⟩ t (e g)
  · intro v hs
    obtain ⟨-, hu, -, -, hK⟩ := GT.locF F v
    have hfix : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2), ∀ g, (fun g => ψ (e g)) (g * GT.jFin v k) = ψ (e g) := fun k hk' g => by
      show ψ (e (g * GT.jFin v k)) = ψ (e g)
      rw [map_mul, hjF]
      exact congrFun (hk v hs k hk') (e g)
    refine ⟨fun k g => hfix _ ((hK _).2 ⟨k, rfl⟩) g, fun ϖ hϖ g => ?_⟩
    rw [← Up.hecke_eq ((hu ϖ).2.2 hϖ) hfix g]
    obtain ⟨-, -, hsph, hsat⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds F 2 π v
    obtain ⟨α, hα⟩ := hsph.1 hs
    have h := RamanujanSelberg.upH RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds F 2 π v α hα ψ hψ (hk v hs) ϖ hϖ 1 (by norm_num) (e g)
    rw [hsat α hα, ← Up.esymm_one]
    have e1 : ∀ k, e (g * RamanujanSelberg.finitePlaceEmbedding v k) = e g * AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v k := fun k => by
      rw [map_mul]; exact congrArg _ (hjF v k)
    simp only [RamanujanSelberg.hecke, e1]
    rw [h]
    have q1 : RamanujanSelberg.q v = (TotallyRealModularity.q v : ℝ) := rfl
    rw [q1]
    simp
end TotallyRealModularity.NebentypusAutomorphicForms
namespace TotallyRealModularity.NebentypusAutomorphicForms
section
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
set_option linter.unusedVariables false
theorem ft0 : SerreNebentypus.T.FormTOf := by
  intro tr inf up tw F _ _ _ k _ σ π hW
  have hk : IsTotallyReal k := IsTotallyReal.ofRingEquiv σ.symm
  obtain ⟨p, hp, h⟩ := tr F k σ.symm
  obtain ⟨⟨⟨n, ρ⟩, hn, hu⟩, e, hi, hv⟩ := h ⟨⟨2, π⟩, two_pos, hW.1⟩
  have e' : n = 2 := e
  subst e'
  have hW2 : QuaternionJacquetLanglands.IsWeightTwo ρ := by
    refine (inf F ρ hu).2 fun τ => ?_
    have h1 := hi (τ.comp (σ : k →+* F))
    have h2 : (τ.comp (σ : k →+* F)).comp (σ.symm : F →+* k) = τ := by ext; simp
    rw [h2] at h1
    exact h1.trans (((inf k π hW.1).1 hW) _)
  obtain ⟨φ, h0, hl, hs⟩ := up F ρ hW2
  obtain ⟨ψ, h1, hk', hw⟩ := tw F φ h0
  have hlev := ModularityStatementComparison.keep_open hk' hl
  refine ⟨ψ, ⟨h1.1, fun w hw' => ⟨hw w hw', (h1.2 w hw').2.2⟩, fun v => ?_⟩, fun v u hiff hS => ?_⟩
  · simp only [ModularityStatementComparison.jFin_eq]
    exact hlev.preimage (ModularityStatementComparison.continuous_kk v)
  · have hpu : p u = v := by
      refine IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun y => ?_)
      rw [hp, hiff]
      have : RingOfIntegers.mapRingHom (σ : k →+* F) (RingOfIntegers.mapRingHom (σ.symm : F →+* k) y) = y := by
        ext; simp
      rw [this]
    subst hpu
    have hq : q u = q (p u) := (goodModelTransport_holds k F σ _ u hiff).1
    obtain ⟨h2, h3⟩ := hs (p u) ((hv u).1.2 hS)
    have e2 : RamanujanSelberg.satR ρ (p u) = RamanujanSelberg.satR π u := (hv u).2.1 hS
    refine ⟨ModularityStatementComparison.keep_unr hk' h2, ?_⟩
    have h4 := ModularityStatementComparison.keep_hecke hk' h3
    rw [e2, ← hq] at h4
    exact h4
end
end TotallyRealModularity.NebentypusAutomorphicForms
end
end
section
open NumberField MeasureTheory Matrix Complex Set Filter Topology
open NumberField.InfinitePlace.Completion
open scoped Classical ContDiff Matrix.Norms.Operator Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.NebentypusAutomorphicForms
open AutomorphicRepresentationsGL hiding IsCusp
open TotallyRealModularity.SmoothingRotationAverages
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
open GT (cv AdelicGLTwo₄ G2 M2 IsAdelicCuspFormGLTwo IsE jInf)
open SerreNebentypus (IsCasimirZeroCentralInvariant)
variable {K : Type} [Field K] [NumberField K] {a : ArchimedeanMatrixAlgebra₂ K 2 → ℂ} {e : GT.G K ≃ₜ* AdelicGLTwo₄ K}
theorem dg (t : ℝˣ) : (GT.diag t t : G2 ℝ) = GeneralLinearGroup.scalar (Fin 2) t := Units.ext (by
  ext a b; fin_cases a <;> fin_cases b <;> simp [GT.diag, GeneralLinearGroup.scalar])
theorem continuous_smoothing_of_casimirZero (ν : Measure (ArchimedeanGL₃ K 2)) [ν.IsHaarMeasure] {φ : GT.G K → ℂ} (h : IsCasimirZeroCentralInvariant φ) (hE : IsE e) (ta : IsArchimedeanTestFunction a) :
    Continuous (ps e ν a φ) := by
  have hC : IsAdelicCuspFormGLTwo (GT.RealPlaceSelbergFunctional.pb e φ) := GT.isoC GT.isoB K e φ hE h.1
  exact (RankinSelbergTheory.S1.isBoundedCuspidal_convolution ν (cuB hC) ⟨RankinSelbergTheory.S1.tcc ta, RankinSelbergTheory.S1.tcs ta⟩).cont.comp e.continuous
theorem casimir_smoothing_eq_zero₂ (ν : Measure (ArchimedeanGL₃ K 2)) [ν.IsHaarMeasure] {φ : GT.G K → ℂ} (h : IsCasimirZeroCentralInvariant φ) (hE : IsE e) (ta : IsArchimedeanTestFunction a) (w : RP K) (g) :
    GT.casimir (GT.lie (jInf w.1 (ringEquivRealOfIsReal w.2))) (ps e ν a φ) g = 0 := by
  have hj := (GT.isoB K e hE).2.2.1 w
  have hc : Continuous (GT.RealPlaceSelbergFunctional.pb e φ) := h.1.cont.comp e.symm.continuous
  have hs : RankinSelbergTheory.Sm (cv ν a (GT.RealPlaceSelbergFunctional.pb e φ)) := RankinSelbergTheory.S1.smooth_convolution_test ta hc
  obtain ⟨ι, _, c, X, Y, hA, hCas, -⟩ := GT.realCasimir_invariantTensor
  obtain ⟨sm, hl, -⟩ := h.2 w.1 w.2
  obtain ⟨s2, ev⟩ := GT.ConjugationInvariantBump₂.inheritsInvariantEigenvalues_cv (GT.ConjugationInvariantBump₂.plR w) ν hc ta hs ι c X Y 0 hA (GT.RealPlaceSelbergFunctional.contDiffTwoAlong_pullback hj sm) (fun g => by
    rw [← hCas, GT.RealPlaceSelbergFunctional.casimir_pullback (GT.RealPlaceSelbergFunctional.lie_pullback hj), hl]; simp)
  have := GT.RealPlaceSelbergFunctional.casimir_pullback (GT.RealPlaceSelbergFunctional.lie_pullback hj) (ps e ν a φ) (e g)
  rw [pb_ps_eq_cv_pb, hCas, ev, e.symm_apply_apply] at this
  simpa using this.symm
theorem sc_ps (hE : IsE e) (ν : Measure (ArchimedeanGL₃ K 2)) (w : RP K) {φ : GT.G K → ℂ}
    (hs : ∀ (t : ℝˣ) g, φ (g * jw w (GT.diag t t)) = φ g) (t : ℝˣ) (g : GT.G K) :
    ps e ν a φ (g * jw w (GT.diag t t)) = ps e ν a φ g := by
  have c : ∀ y : AdelicGLTwo₄ K, e (jw w (GT.diag t t)) * y = y * e (jw w (GT.diag t t)) := fun y => by
    rw [map_jw_eq_jR hE, dg, AutomorphicRepresentationsGL.Loc.jR_scalar_eq_scA_detA, AutomorphicRepresentationsGL.adelicScalar_comm]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have m : e.symm (e (g * jw w (GT.diag t t)) * (x, 1)) = e.symm (e g * (x, 1)) * jw w (GT.diag t t) := by
    apply e.injective
    rw [e.apply_symm_apply, map_mul e (e.symm _), e.apply_symm_apply, map_mul, mul_assoc, c, mul_assoc]
  show a (rI x) * φ (e.symm (e (g * jw w (GT.diag t t)) * (x, 1))) = a (rI x) * φ (e.symm (e g * (x, 1)))
  rw [m, hs]
theorem isCasimirZeroCentralInvariant_ps (hE : IsE e) (ν : Measure (ArchimedeanGL₃ K 2)) [ν.IsHaarMeasure] {φ : GT.G K → ℂ} (h : IsCasimirZeroCentralInvariant φ) (ta : IsArchimedeanTestFunction a)
    (hne : ps e ν a φ ≠ 0) : IsCasimirZeroCentralInvariant (ps e ν a φ) :=
  ⟨GT.isoD GT.isoB GT.sanDom K e _ hE (cb_cv_of_ne_zero ν (GT.isoC GT.isoB K e φ hE h.1) ta (ps_ne hne)),
    fun w hw => ⟨smooth_ps ν h.1.cont hE ta ⟨w, hw⟩, casimir_smoothing_eq_zero₂ ν h hE ta ⟨w, hw⟩, sc_ps hE ν ⟨w, hw⟩ (h.2 w hw).2.2⟩⟩
theorem even_weight_of_scalar_invariant {u : GT.G K → ℂ} (h : IsCasimirZeroCentralInvariant u) (w : RP K) (m : ℤ)
    (hw : ∀ (t : ℝ) g, u (g * jw w (RotationMatrix t)) = exp (m * t * I) * u g) : Even m := by
  obtain ⟨g₀, hg⟩ : ∃ g, u g ≠ 0 := Function.ne_iff.1 h.1.ne
  have c : (-1 : G2 ℝ) = GT.diag (-1 : ℝˣ) (-1 : ℝˣ) := Units.ext (by
    ext a b; fin_cases a <;> fin_cases b <;> simp [GT.diag])
  have := hw Real.pi g₀
  rw [Rt_pi_eq_neg_one, c, (h.2 w.1 w.2).2.2] at this
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (mul_right_cancel₀ hg ((one_mul _).trans this)).symm
  have pi : (Real.pi : ℂ) * I ≠ 0 := by simp
  have : (m : ℂ) = ((n + n : ℤ) : ℂ) := by
    apply mul_right_cancel₀ pi
    push_cast
    linear_combination hn
  exact ⟨n, by exact_mod_cast this⟩
theorem two_le_abs_weight_of_casimirZero [IsTotallyReal K] (hM : GT.Main) {u : GT.G K → ℂ} (h : IsCasimirZeroCentralInvariant u) (w : RP K) (m : ℤ)
    (hw : ∀ (t : ℝ) g, u (g * jw w (RotationMatrix t)) = exp (m * t * I) * u g) : 2 ≤ |m| := by
  obtain ⟨sm, hc, -⟩ := h.2 w.1 w.2
  rcases (hM K (Or.inl inferInstance)).2.2.1 u w.1 w.2 m 0 h.1 sm hw (fun g => by rw [hc, zero_mul]) with ⟨x, h1, h2⟩ | ⟨k, h1, h2, -⟩
  · have : x = 0 := by exact_mod_cast h2.symm
    linarith
  · exact h1.trans h2
theorem step [IsTotallyReal K] (hM : GT.Main) (hL : TotallyRealModularity.Low) (hE : IsE e) (ν : Measure (ArchimedeanGL₃ K 2)) [ν.IsHaarMeasure] [SFinite ν]
    {φ : GT.G K → ℂ} (h : IsCasimirZeroCentralInvariant φ) (ta : IsArchimedeanTestFunction a) (hne : ps e ν a φ ≠ 0) (w : RP K) :
    ∃ a' : ArchimedeanMatrixAlgebra₂ K 2 → ℂ, IsArchimedeanTestFunction a' ∧ ps e ν a' φ ≠ 0 ∧ (∀ (t : ℝ) g, ps e ν a' φ (g * jw w (RotationMatrix t)) = exp (2 * t * I) * ps e ν a' φ g) ∧
      ∀ w', w ≠ w' → ∀ k s, (∀ g, ps e ν a φ (g * jw w' k) = s * ps e ν a φ g) →
        ∀ g, ps e ν a' φ (g * jw w' k) = s * ps e ν a' φ g := by
  have hφ := h.1.cont
  have hu := continuous_smoothing_of_casimirZero ν h hE ta
  obtain ⟨g₀, hg⟩ : ∃ g, ps e ν a φ g ≠ 0 := Function.ne_iff.1 hne
  obtain ⟨m, hm⟩ := four hE ν ta w hφ hu hg
  have hz (x : G2 ℝ) : Continuous fun θ => RotationMatrix θ * x := continuous_Rt.mul continuous_const
  set a₁ := av (ch m) (yy w fun θ => RotationMatrix θ * 1) a with ha₁
  have t₁ : IsArchimedeanTestFunction a₁ := tst_av_of_continuous ta (continuous_angleCharacter m) (continuous_yy₂ w (hz 1))
  have n₁ : ps e ν a₁ φ ≠ 0 := fun z => hm (congrFun z g₀)
  have C₁ := isCasimirZeroCentralInvariant_ps hE ν h t₁ n₁
  have u₁ := continuous_smoothing_of_casimirZero ν h hE t₁
  have w₁ := wt_same hE ν ta m w 1 hφ hu
  obtain ⟨sm, hc, -⟩ := C₁.2 w.1 w.2
  obtain ⟨g₁, hg₁⟩ : ∃ g, ps e ν a₁ φ g ≠ 0 := Function.ne_iff.1 n₁
  set f : G2 ℝ → ℂ := fun x => ps e ν a₁ φ (g₁ * jw w x) with hf
  have f0 : f ≠ 0 := fun z => hg₁ (by simpa [hf] using congrFun z 1)
  obtain ⟨x, y, hxy⟩ := hL f m (fun g => by
      obtain ⟨Φ, c1, c2⟩ := sm (g₁ * jw w g)
      exact ⟨Φ, c1, fun k => by simpa [hf, mul_assoc] using c2 k⟩) f0 (two_le_abs_weight_of_casimirZero hM C₁ w m w₁) (even_weight_of_scalar_invariant C₁ w m w₁)
    (fun θ g => by
      show ps e ν a₁ φ (g₁ * jw w (g * RotationMatrix θ)) = _ * ps e ν a₁ φ (g₁ * jw w g)
      rw [map_mul, ← mul_assoc]
      exact w₁ θ _) (fun g => by
      have := hc (g₁ * jw w g)
      simp only [GT.casimir, lie_pull (jw w) g₁, hf] at this ⊢
      exact this)
  set a₂ := av (ch 2) (yy w fun θ => RotationMatrix θ * y) a₁ with ha₂
  refine ⟨a₂, tst_av_of_continuous t₁ (continuous_angleCharacter 2) (continuous_yy₂ w (hz y)), fun z => hxy ?_, fun t g => ?_, fun w' hw k s hk g => ?_⟩
  · have := congrFun z (g₁ * jw w x)
    rw [smoothing_average_eq_integral hE ν t₁ (continuous_angleCharacter 2) w (hz y) hφ, integral_angleInterval_eq] at this
    refine Eq.trans (intervalIntegral.integral_congr fun θ _ => ?_) this
    simp [hf, ch, mul_assoc]
  · simpa using wt_same hE ν t₁ 2 w y hφ u₁ t g
  · exact weight_smoothing_average hE ν t₁ (continuous_angleCharacter 2) hw (hz y) hφ k s (weight_smoothing_average hE ν ta (continuous_angleCharacter m) hw (hz 1) hφ k s hk) g
theorem all [IsTotallyReal K] (hM : GT.Main) (hL : TotallyRealModularity.Low) (hE : IsE e) (ν : Measure (ArchimedeanGL₃ K 2)) [ν.IsHaarMeasure] [SFinite ν]
    {φ : GT.G K → ℂ} (h : IsCasimirZeroCentralInvariant φ) (ta : IsArchimedeanTestFunction a) (hne : ps e ν a φ ≠ 0) (S : Finset (RP K)) :
    ∃ a' : ArchimedeanMatrixAlgebra₂ K 2 → ℂ, IsArchimedeanTestFunction a' ∧ ps e ν a' φ ≠ 0 ∧
      ∀ w ∈ S, ∀ (t : ℝ) g, ps e ν a' φ (g * jw w (RotationMatrix t)) = exp (2 * t * I) * ps e ν a' φ g := by
  induction S using Finset.induction_on with
  | empty => exact ⟨a, ta, hne, by simp⟩
  | insert w S hw ih =>
    obtain ⟨a₁, t₁, n₁, h₁⟩ := ih
    obtain ⟨a₂, t₂, n₂, h₂, h₃⟩ := step hM hL hE ν h t₁ n₁ w
    refine ⟨a₂, t₂, n₂, fun w' hw' t g => ?_⟩
    rcases Finset.mem_insert.1 hw' with rfl | hS
    · exact h₂ t g
    · exact h₃ w' (fun e => hw (e ▸ hS)) _ _ (h₁ w' hS t) g
theorem tw0 : SerreNebentypus.T.ToWeightTwoOfLowering := fun hM hL F _ _ _ φ h => by
  obtain ⟨e, hE⟩ := GT.isoA F
  have h0 : GT.RealPlaceSelbergFunctional.pb e φ ≠ 0 := fun z => h.1.ne (funext fun g => by simpa [GT.RealPlaceSelbergFunctional.pb] using congrFun z (e g))
  obtain ⟨ν, a, hν, ta, hc, -⟩ := GT.bump F (GT.RealPlaceSelbergFunctional.pb e φ) (h.1.cont.comp e.symm.continuous) h0
  have := hν
  have hne : ps e ν a φ ≠ 0 := fun z => hc (funext fun g => by simpa [ps] using congrFun z (e.symm g))
  obtain ⟨a', t', n', hw⟩ := all hM hL hE ν h ta hne Finset.univ
  have C := isCasimirZeroCentralInvariant_ps hE ν h t' n'
  exact ⟨ps e ν a' φ, C, keep_ps hE ν t' h.1.cont, fun w hw' =>
    ⟨(C.2 w hw').1, hw ⟨w, hw'⟩ (Finset.mem_univ _), (C.2 w hw').2.1⟩⟩
end TotallyRealModularity.NebentypusAutomorphicForms
namespace TotallyRealModularity.SerreNebentypus
theorem upC : T.WeightTwoCasimirZeroFormExists := NebentypusAutomorphicForms.up0
theorem toWeightTwoOfLowering_holds₂ : T.ToWeightTwoOfLowering := NebentypusAutomorphicForms.tw0
theorem formTOf : T.FormTOf := NebentypusAutomorphicForms.ft0
end TotallyRealModularity.SerreNebentypus
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.NebentypusCharacter
open Se
variable {l : ℕ} [Fact l.Prime]

lemma norm_eps (g : G) : ‖eps l g‖ = 1 := by
  have h0 : eps l g = (((cyclotomicCharacter Qb l g.toRingEquiv : ℤ_[l]ˣ) : ℤ_[l]) : ℚ_[l]) := rfl
  rw [h0, PadicAlgCl.norm_extends]
  exact PadicInt.isUnit_iff.1 (Units.isUnit _)

end TotallyRealModularity.NebentypusCharacter

end
end
section
namespace TotallyRealModularity.SerreNebentypus
theorem kw : T.KhareWintenbergerNebentypus := khareWintenberger_implication₂ glob ad0 TotallyRealModularity.pres cnt (obsOf PolarisedDeformation.GreenbergWilesCohomology.obstruction_bound_odd)
theorem flat : T.LocalCrystallineLift ∧ T.CrystallineReductionFlat :=
  flatOf fun p _ => ⟨FontaineLaffaille.h1u p, FontaineLaffaille.rk2 p, FontaineLaffaille.triOf p (FontaineLaffaille.h1u p), FontaineLaffaille.ss p, FontaineLaffaille.u2 p⟩
end TotallyRealModularity.SerreNebentypus
end
