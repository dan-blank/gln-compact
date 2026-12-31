import Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.ClosedConditionsOnPoints
import Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.Defs
import Reciprocity.RegularWeight.ModuliSpaces.Correspondences.Statement
import Reciprocity.RegularWeight.ModuliSpaces.PELModuli.ObjectDescent
import Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.OrdersAndHeight
import Reciprocity.RegularWeight.ModuliSpaces.PELModuli.HodgeBundleFrames
import Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.Degrees
import Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.StandardFlag
import Reciprocity.RegularWeight.AbelianVarieties.LevelStructures.TorsionBijections
import Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.HasseMatrixIsogeny
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
set_option linter.style.haveILetI false
namespace IwahoriModel.KillsKernelCriterion
open _root_.MiddleDegreeVanishing.ZeroSectionKernelAffine (ker_aff pt_zero_iff exists_ideal_baseChange_le_ker_iff zeroSec)
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
theorem kills_iff {T A : Type} [CommRing T] [CommRing A] {g : ℕ} {σ : T →+* A} {X Y Z : AbS T g}
    {X' Y' Z' : AbS A g} {gX : X'.A ⟶ X.A} {gY : Y'.A ⟶ Y.A} {gZ : Z'.A ⟶ Z.A} (hX : IsBC σ X X' gX)
    (hY : IsBC σ Y Y' gY) (hZ : IsBC σ Z Z' gZ) {h : Hom X Y} {f : Hom X Z} {h' : Hom X' Y'} {f' : Hom X' Z'}
    (eh : Hom.m h' ≫ gY = gX ≫ Hom.m h) (ef : Hom.m f' ≫ gZ = gX ≫ Hom.m f) {K : Type} [CommRing K]
    [Algebra T K] (k : Sp K ⟶ X.A) (hkX : k ≫ X.f = spm (algebraMap T K))
    (hkh : k ≫ Hom.m h = spm (algebraMap T K) ≫ zeroSec Y)
    (univ : ∀ (A' : Type) [CommRing A'] (x : Sp A' ⟶ X.A), x ≫ Hom.m h = (x ≫ X.f) ≫ zeroSec Y →
      ∃ u : K →+* A', spm u ≫ k = x) :
    IsogenyCorrespondence.Kills h' f' ↔ ∀ (A' : Type) [CommRing A'] (β : K →+* A') (α : A →+* A'),
      β.comp (algebraMap T K) = α.comp σ → spm β ≫ k ≫ Hom.m f = spm β ≫ spm (algebraMap T K) ≫ zeroSec Z := by
  constructor
  · intro H A' _ β α hc
    letI : Algebra A A' := α.toAlgebra
    have hy : (spm β ≫ k) ≫ X.f = spm (algebraMap A A') ≫ spm σ := by
      rw [Category.assoc, hkX, ← UnitaryShimuraModels.Cl.specMap_comp_eq₁₃, hc, UnitaryShimuraModels.Cl.specMap_comp_eq₁₃]
    obtain ⟨x, hx⟩ := UnitaryShimuraModels.Cl.push_surj hX (spm (algebraMap A A')) ⟨spm β ≫ k, hy⟩
    have hx1 : x.1 ≫ gX = spm β ≫ k := congrArg Subtype.val hx
    have h0 : Hom.app h' _ x = 0 := by
      rw [pt_zero_iff hY, Hom.app_val, Category.assoc, eh, ← Category.assoc, hx1, ← hy]
      simp only [Category.assoc, hkh, hkX]
    have := H A' x h0
    rw [pt_zero_iff hZ, Hom.app_val, Category.assoc, ef, ← Category.assoc, hx1, ← hy] at this
    simpa only [Category.assoc, hkX] using this
  · intro H A' _ _ x hx
    rw [pt_zero_iff hY, Hom.app_val, Category.assoc, eh] at hx
    have hxX : (x.1 ≫ gX) ≫ X.f = spm (algebraMap A A') ≫ spm σ := by
      rw [Category.assoc, hX.pb.w, ← Category.assoc, x.2]
    obtain ⟨u, hu⟩ := univ A' (x.1 ≫ gX) (by rw [hxX]; simpa only [Category.assoc] using hx)
    have hc : u.comp (algebraMap T K) = (algebraMap A A').comp σ := by
      apply UnitaryShimuraModels.Hf.specMap_injective₇
      rw [UnitaryShimuraModels.Cl.specMap_comp_eq₁₃, UnitaryShimuraModels.Cl.specMap_comp_eq₁₃, ← hkX, ← Category.assoc, hu, hxX]
    have e := H A' u _ hc
    rw [pt_zero_iff hZ, Hom.app_val, Category.assoc, ef, ← Category.assoc, ← hu, Category.assoc, e,
      ← Category.assoc, ← UnitaryShimuraModels.Cl.specMap_comp_eq₁₃, hc, UnitaryShimuraModels.Cl.specMap_comp_eq₁₃]
theorem kill_part {T : Type} [CommRing T] [IsNoetherianRing T] {g : ℕ} (X Y Z : AbS T g) (h : Hom X Y)
    (f : Hom X Z) (hh : IsIsog h) : ∃ J : Ideal T, ∀ (A : Type) [CommRing A] (σ : T →+* A) (X' Y' Z' : AbS A g)
    (gX : X'.A ⟶ X.A) (gY : Y'.A ⟶ Y.A) (gZ : Z'.A ⟶ Z.A) (h' : Hom X' Y') (f' : Hom X' Z'), IsBC σ X X' gX →
    IsBC σ Y Y' gY → IsBC σ Z Z' gZ → Hom.m h' ≫ gY = gX ≫ Hom.m h → Hom.m f' ≫ gZ = gX ≫ Hom.m f →
    (IsogenyCorrespondence.Kills h' f' ↔ J ≤ RingHom.ker σ) := by
  obtain ⟨hfin, hfl, -⟩ := hh
  haveI := hfin
  haveI := hfl
  obtain ⟨K, _, _, k, hKf, hKp, hkX, hkh, univ⟩ := ker_aff h (zeroSec Y) (0 : Y.Pt (𝟙 _)).2
  have := Z.bundle.proper
  obtain ⟨JB, hJB⟩ := UnitaryShimuraModels.Md.IsClosedCondition.eq Z.f (k ≫ Hom.m f) (spm (algebraMap T K) ≫ zeroSec Z) (by
    rw [Category.assoc, Hom.over, hkX, Category.assoc, (0 : Z.Pt (𝟙 _)).2, Category.comp_id])
  haveI := hKf
  haveI := hKp
  obtain ⟨J, hJ⟩ := exists_ideal_baseChange_le_ker_iff (T := T) JB
  refine ⟨J, fun A _ σ X' Y' Z' gX gY gZ h' f' hX hY hZ eh ef => ?_⟩
  rw [kills_iff hX hY hZ eh ef k hkX hkh univ, ← hJ A σ]
  exact ⟨fun H A' _ β α hc => (hJB A' β).1 (H A' β α hc), fun H A' _ β α hc => (hJB A' β).2 (H A' β α hc)⟩
end IwahoriModel.KillsKernelCriterion
namespace IwahoriModel.IsogenyCorrespondence
theorem killsKernelIsClosed_holds : KillsKernelIsClosed := by
  intro T _ _ g X Y Z h f
  refine ⟨fun hh => KillsKernelCriterion.kill_part X Y Z h f hh, fun L N hL hN hL' hN' => ?_, fun x => MiddleDegreeVanishing.AbelianSchemeClosedConditions.section_eq_zero_iff_le_ker X x⟩
  obtain ⟨hs⟩ := UnitaryShimuraModels.Hf.exists_homScheme X Z L hL hL' N hN hN'
  exact MiddleDegreeVanishing.AbelianSchemeClosedConditions.exists_ideal_hom_eq_zero_iff_le_ker f hs
end IwahoriModel.IsogenyCorrespondence
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace IwahoriModel.IsogenyCorrespondence.DegreeBaseChange
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
section bc
variable {R S S' : Type} [CommRing R] [CommRing S] [CommRing S'] {g : ℕ}
theorem nsmul_id_baseChange₂ {σ : R →+* S} {X : AbS R g} {X' : AbS S g} {a : X'.A ⟶ X.A} (hX : IsBC σ X X' a) (n : ℕ) :
    Hom.m (n • Hom.id X') ≫ a = a ≫ Hom.m (n • Hom.id X) := by
  obtain ⟨b, hb⟩ := bcHom_holds R S σ g g X X' a X X' a hX hX
  rw [← (hb _).1, map_nsmul, ← (hb (Hom.id X)).2 (Hom.id X') (by simp)]
end bc
end IwahoriModel.IsogenyCorrespondence.DegreeBaseChange
namespace IwahoriModel.IsogenyCorrespondence
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS DegreeBaseChange
theorem qiLoc : QuasiInverseIsLocal := by
  intro T _ _ g X Y φ ψ₀ n m hn hψ H
  have hiso : IsIsog φ := (isogOf_holds T g X Y φ ψ₀ n hn hψ).1
  obtain ⟨J, hJ⟩ := (killsKernelIsClosed_holds T g X Y X φ (m • Hom.id X)).1 hiso
  have hJ0 : J = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    by_contra hx0
    obtain ⟨A, _, σ, X', Y', a, b, φ', ψ', hσ, hX, hY, hc, hq⟩ := H x hx0
    have hk : Kills φ' (m • Hom.id X') := by
      intro B _ _ y h0
      have e : Hom.app (Hom.comp ψ' φ') _ y = 0 := by
        rw [Hom.comp_app, h0]; simp
      rw [hq] at e
      exact e
    exact hσ ((hJ A σ X' Y' X' a b a φ' (m • Hom.id X') hX hY hX hc (nsmul_id_baseChange₂ hX m)).1 hk hx)
  have hk := (hJ T (RingHom.id T) X Y X (𝟙 _) (𝟙 _) (𝟙 _) φ (m • Hom.id X) (IsBC.id X) (IsBC.id Y) (IsBC.id X)
    (by simp) (by simp)).2 (by rw [hJ0]; exact bot_le)
  obtain ⟨χ, hχ, -⟩ := factor_holds T g g g X Y X φ (m • Hom.id X) hiso hk
  exact ⟨χ, hχ⟩
end IwahoriModel.IsogenyCorrespondence
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
noncomputable section
namespace UnitaryVanishing.KernelDivisibilityAtPoints
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS IwahoriModel.SG IwahoriModel.IsogenyCorrespondence

variable {c : AllPlacesAboveLSetting} {Jf : c.ι → Finset ℕ}

theorem specMap_ringHomId (T : Type) [CommRing T] : spm (RingHom.id T) = 𝟙 _ := by simp [spm]

theorem iso_at (hO : ObjAt) {Ω : Type} [Field Ω] {s : c.O₀ →+* Ω} {x : Sp Ω ⟶ c.S.X} {u u₀ : NaiveModuliObject c.i Ω}
    (hu : c.cx.IsObjectAtPoint s x u) (h₀ : c.cx.IsObjectAtPoint s x u₀) : u₀.Iso u := by
  have hA : c.cx.IsObjectAtPoint ((RingHom.id Ω).comp s) (spm (RingHom.id Ω) ≫ x) u₀ := by
    rw [RingHom.id_comp, specMap_ringHomId, Category.id_comp]; exact h₀
  obtain ⟨g, hg⟩ := ((hO c.cx).2.2.1 Ω Ω s (RingHom.id Ω) x u u₀ hu).1 hA
  obtain ⟨θ, hm, hi, hl, -, -⟩ := (hO c.cx).2.2.2.2.2.1 Ω u u₀ s g hg
  subst hm
  refine ⟨θ, hi, hl, hg.2.2.1, fun j => ?_, fun r => ?_⟩
  · rw [hg.2.2.2.1 j, specMap_ringHomId, Category.id_comp]
  · rw [hg.2.2.2.2 r, specMap_ringHomId, Category.id_comp]

theorem lat_le (a : c.ι) {b b' : ℕ} (h : b ≤ b') :
    UnitarySimilitudeShimura.lat (c.v a) (2 * Rank.r) (c.dl a b) ⊆ UnitarySimilitudeShimura.lat (c.v a) (2 * Rank.r) (c.dl a b') := by
  induction b', h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact ih.trans (JumpCoordinateCovering.lat_mono (c.lw a).deg n)

theorem ker_pt₉ (hK : ModuliProblemHypotheses) (hk : KerPt) (hG : LocalGroupProperties) (X : FlagLevelScheme c (sJ Jf)) {Ω : Type} [Field Ω]
    [IsAlgClosed Ω] [CharZero Ω] (s : c.O₀ →+* Ω) (hs : Function.Injective s) (z : Sp Ω ⟶ X.C)
    (hz : z ≫ X.toXL₀.f = spm s) (u : NaiveModuliObject c.i Ω) (hu : c.cx.IsObjectAtPoint s (z ≫ X.π) u) (a : c.ι) (b b' : ℕ)
    (hb : (a, b) ∈ sJ Jf) (hb' : (a, b') ∈ sJ Jf) (hbb : b < b') (u₁ u₂ : NaiveModuliObject c.i Ω) (φ₁ : Hom u.X u₁.X)
    (φ₂ : Hom u.X u₂.X) (R₁ : (c.SubgroupSchemeAtPlace a b).Rep s (z ≫ X.pr (a, b) hb) u u₁ φ₁)
    (R₂ : (c.SubgroupSchemeAtPlace a b').Rep s (z ≫ X.pr (a, b') hb') u u₂ φ₂) (x : u.X.P Ω)
    (hx : c.L.KernelAtPlace (c.w a) (X := toAbelianSchemeWithAction u) φ₁ Ω x) : Hom.app φ₂ _ x = 0 := by
  obtain ⟨p, ⟨u₀, ⟨θ₀, hθ₀⟩, h₀⟩, hpts⟩ := X.surj Ω s z hs hz
  obtain ⟨θ, hθ⟩ := IsogenyThroughLevelPoints.isLevelImageBy_of_iso hθ₀ (iso_at hK.objAt hu h₀)
  have hb1 : 1 ≤ b ∧ b < 2 * Rank.r := ⟨hb.1, hb.2.1⟩
  have hb2 : 1 ≤ b' ∧ b' < 2 * Rank.r := ⟨hb'.1, hb'.2.1⟩
  have K₁ := ((hk c a _ (c.SubgroupSchemeAtPlace a b) Ω s _ u u₁ φ₁ p θ (by omega) (Nat.sub_le _ _) hs R₁ hθ (c.dl a b)
    ((hG c).1 a b (by omega)).1).1).1 (hpts (a, b) hb)
  have K₂ := ((hk c a _ (c.SubgroupSchemeAtPlace a b') Ω s _ u u₂ φ₂ p θ (by omega) (Nat.sub_le _ _) hs R₂ hθ (c.dl a b')
    ((hG c).1 a b' (by omega)).1).1).1 (hpts (a, b') hb')
  obtain ⟨n, hn, -⟩ := hx.2
  obtain ⟨y, rfl⟩ := UnitaryVanishing.TorsionMarkingLocal.gRead_char p θ hθ a x ⟨_, pow_pos c.L.prime.pos n, hn⟩ hx.2
  exact (K₂ y).2 (lat_le a hbb.le ((K₁ y).1 hx.1))

end UnitaryVanishing.KernelDivisibilityAtPoints
end
end
