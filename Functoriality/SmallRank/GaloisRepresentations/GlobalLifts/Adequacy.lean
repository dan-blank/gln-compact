import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Defs
import Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.SL2Perfect
import Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
import Functoriality.SmallRank.EllipticCurves.TateModule.WeierstrassScheme
import Functoriality.SmallRank.GaloisRepresentations.Adequacy.DihedralCase
import Functoriality.SmallRank.Algebra.PatchingAlgebra.IrreducibleProducts
import Functoriality.SmallRank.Algebra.PatchingAlgebra.FullSupport
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open PolarisedDeformation (Big)
open EllipticTateModule (IsOpenKernelHom ez um)
open EllipticTateModule.BigImagePersistence
noncomputable section
namespace TotallyRealModularity.SLTwoPerfect
variable {l : ℕ} [Fact l.Prime]

lemma eb_eq_modCyclotomicCharacter (g : G) : eb l g = (modCyclotomicCharacter l g : ZMod l) := rfl

lemma mem_gal_cyclotomic_of_modCyclotomic_eq_one {g : G} (h : eb l g = 1) : g ∈ Gal (cyc l) := mem_cyc.2 (Units.ext h)

lemma eb_eq_one_of_mem_Gal_cyc {g : G} (h : g ∈ Gal (cyc l)) : eb l g = 1 := by rw [eb_eq_modCyclotomicCharacter, mem_cyc.1 h]; rfl

theorem sl_in {F L : Fld} {r : Rep 2 (ZMod l)} (hl : 5 ≤ l) (hFL : F ≤ L) (un : UnramIn l L) (res : IsBigResidualCyclotomicDet F r) :
    (∀ s : GL (Fin 2) (ZMod l), s.val.det = 1 → ∃ g ∈ Gal L ⊓ Gal (cyc l), r g = s) := by
  have hL : ∀ {g}, g ∈ Gal L → g ∈ Gal F := fun hg => Gal_anti hFL hg
  have hm := res.fz.1
  have hmL : IsHom (Gal L) r := fun a ha b hb => hm a (hL ha) b (hL hb)
  have odd : l ≠ 2 := by omega
  obtain ⟨P, hP, lP⟩ := exists_over (Fact.out : l.Prime)
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod l) (by rw [ZMod.ringChar_zmod_n]; exact odd)
  have a0 : a ≠ 0 := fun h => ha (h ▸ IsSquare.zero)
  obtain ⟨u, hu⟩ := unitsToZMod_surjective (Units.mk0 a a0)
  obtain ⟨g, gI, gu⟩ := EllipticTateModule.InertiaCyclotomicReciprocity.cyclotomic_surjective_on_inertia P hP lP u
  have gL : g ∈ Gal L := un P hP lP gI
  have gd : (r g).val.det = a := by
    rw [res.det g (hL gL)]; show ((um l (ez l g) : (ZMod l)ˣ) : ZMod l) = a; rw [gu, hu]; rfl
  have sp : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Ine P ≤ Gal F :=
    fun P hP hl g hg => hL (un P hP hl hg)
  have sl : ∀ s : GL (Fin 2) (ZMod l), s.val.det = 1 → s ∈ InertiaImageClosure l r :=
    d2 hl (fun s hs h hh => by
      obtain ⟨t, ht, rfl⟩ := res.full s hs
      exact Hi_conj hm sp ht hh) (h := r g) (Subgroup.subset_closure ⟨P, g, hP, lP, gI, rfl⟩) fun c hc => ha ⟨c, by
        rw [← gd, hc, Matrix.det_smul]; simp [pow_two]⟩
  intro s hs
  obtain ⟨g, gL, rfl⟩ := Hi_lift hmL (fun P hP hl => un P hP hl) (sl s hs)
  exact ⟨g, ⟨gL, mem_gal_cyclotomic_of_modCyclotomic_eq_one (by rw [← res.det g (hL gL)]; exact hs)⟩, rfl⟩

theorem inertia_preserves_SL2 : UnramifiedExtensionKeepsSLTwo := by
  intro l _ F L r hl fd gal un res
  have hL : ∀ {g}, g ∈ Gal L → g ∈ Gal F := fun hg => Gal_anti gal.1 hg
  have sl := sl_in hl gal.1 un res
  have hm := res.fz.1
  have hmL : IsHom (Gal L) r := fun a ha b hb => hm a (hL ha) b (hL hb)
  obtain ⟨N, fN, hN⟩ := res.fz.2
  refine ⟨⟨⟨hmL, N, fN, fun g hg => hN g ⟨hL hg.1, hg.2⟩⟩, fun g hg => res.det g (hL hg), fun s hs => ?_⟩, sl, ?_⟩
  · obtain ⟨g, hg, e⟩ := sl s hs; exact ⟨g, hg.1, e⟩
  obtain ⟨P, hP, lP⟩ := exists_over (Fact.out : l.Prime)
  obtain ⟨v, hv⟩ := unitsToZMod_surjective (-1 : (ZMod l)ˣ)
  obtain ⟨i, iI, iv⟩ := EllipticTateModule.InertiaCyclotomicReciprocity.cyclotomic_surjective_on_inertia P hP lP v
  have iL : i ∈ Gal L := un P hP lP iI
  have ie : eb l i = -1 := by
    show ((um l (ez l i) : (ZMod l)ˣ) : ZMod l) = -1; rw [iv, hv]; rfl
  have hs : (sw l * (r i)⁻¹).val.det = 1 := by
    have h1 : (r i).val.det * ((r i)⁻¹).val.det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul]; simp
    rw [res.det i (hL iL), ie] at h1
    rw [Units.val_mul, Matrix.det_mul]
    have h2 : (sw l).val.det = -1 := by simp [sw, Matrix.det_fin_two]
    rw [h2]
    simpa using h1
  obtain ⟨t, ⟨tL, tc⟩, ht⟩ := sl _ hs
  refine ⟨t * i, mul_mem tL iL, ?_, ?_⟩
  · rw [eb_eq_modCyclotomicCharacter, map_mul, mem_cyc.1 tc, one_mul, ← eb_eq_modCyclotomicCharacter, ie]
  · rw [hmL _ tL _ iL, ht]
    simp [sw, Matrix.trace_fin_two]

end TotallyRealModularity.SLTwoPerfect
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open EllipticTateModule (IsComplexConjugation₄)
noncomputable section
namespace TotallyRealModularity.SLTwoPerfect

lemma cc_mem {K : Fld} (hK : TR K) {c : G} (h : IsComplexConjugation₄ c) : c ∈ Gal K := by
  obtain ⟨φ, hφ⟩ := h
  refine mem_Gal.2 fun x hx => φ.injective ?_
  have := hK.2
  have := hK.1
  have := nf K
  rw [hφ]
  exact RingHom.congr_fun (NumberField.IsTotallyReal.complexEmbedding_isReal (φ.comp K.val.toRingHom)) ⟨x, hx⟩

variable {l : ℕ} [Fact l.Prime]

end TotallyRealModularity.SLTwoPerfect
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A LocalLiftingRing.B TameTaylorWilesSystems.TameRingComponents IsLocalRing Matrix.GeneralLinearGroup
open EllipticTateModule (IsOpenKernelHom)
open PolarisedDeformation (integralCyclotomicChar)
noncomputable section
namespace TotallyRealModularity.Kb
section
variable {A B : Type} [CommRing A] [CommRing B]
def Lo (z : A) : GL (Fin 2) A :=
  ⟨!![1, 0; z, 1], !![1, 0; -z, 1], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
def sg (A : Type) [CommRing A] : ℤˣ →* Aˣ := Units.map (Int.castRingHom A).toMonoidHom
@[simp] lemma coe_sign_unit (u : ℤˣ) : (sg A u : A) = ((u : ℤ) : A) := rfl
end
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} {P : Ideal Zb} {s : Rep 2 (ZMod l)} {φ τ : G}

lemma smz {f : G → ℤ_[l]} (h : Continuous f) (n : ℕ) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal N, (l : ℤ_[l]) ^ n ∣ f g - f 1 := by
  have p : (0 : ℝ) < (l : ℝ) ^ (-n : ℤ) := zpow_pos (by exact_mod_cast (Fact.out : l.Prime).pos) _
  obtain ⟨N, a, b⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1
    (h.continuousAt (x := 1) (Metric.closedBall_mem_nhds _ p))
  exact ⟨N, a, fun g hg => Ideal.mem_span_singleton.1
    ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 (mem_closedBall_iff_norm.1 (b hg)))⟩

structure IsEquivariantInertiaCharacter (F : Fld) (P : Ideal Zb) (t : G → ℤ_[l]) : Prop where
  add : ∀ a ∈ Ine P ⊓ Gal F, ∀ b ∈ Ine P ⊓ Gal F, t (a * b) = t a + t b
  conj : ∀ g ∈ loc F P, ∀ a ∈ Ine P ⊓ Gal F, t (g * a * g⁻¹) = (WeilDeligneTheory.padicCyclotomicCharacter₃ l g).val * t a
  sm : ∀ n : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Ine P ⊓ Gal F, g ∈ Gal N → (l : ℤ_[l]) ^ n ∣ t g

lemma IsEquivariantInertiaCharacter.mq {t : G → ℤ_[l]} (h : IsEquivariantInertiaCharacter F P t) {B : Type} [CommRing B] (j : ℤ_[l] →+* B) {n : ℕ}
    (hn : (l : B) ^ n = 0) (c : B) (f : G → Multiplicative B) (e : ∀ g, f g = .ofAdd (c * j (t g))) :
    IsHom (Ine P ⊓ Gal F) f ∧ Sm (Ine P ⊓ Gal F) f ∧ ∀ g ∈ Ine P ⊓ Gal F, ∃ b : ℕ, f g ^ l ^ b = 1 := by
  refine ⟨fun a x b y => by simp [e, h.add a x b y, mul_add], (h.sm n).imp fun N h => ⟨h.1, fun g a b => ?_⟩,
    fun g _ => ⟨n, by rw [e, ← ofAdd_nsmul]; simp [hn]⟩⟩
  obtain ⟨w, hw⟩ := h.2 g a b
  simp [e, hw, hn]

end TotallyRealModularity.Kb
end
end
