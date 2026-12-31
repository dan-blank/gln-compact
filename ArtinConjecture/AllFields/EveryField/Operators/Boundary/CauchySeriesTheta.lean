import ArtinConjecture.AllFields.EveryField.Operators.Boundary.CauchySeries
import ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.BoundaryTheta
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical ArtinAllFields.EF.MC
namespace ArtinAllFields.EF.Op.BoundaryOperators
open Filter _root_.ArtinAllFields.Cx
open MC (LaurentRing₃ FieldChoices GlobalChoices₂)
open MC.Th (idelicThetaOperator Adm)
open MC.MainConjecturePropagation.ThetaPropagation (lmap)
open scoped ArtinAllFields.EF.MC.MainConjecturePropagation.ThetaPropagation
open Sh (Oper)
open ArtinSoluble.L.Loc (Z2)
variable {p n : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {𝔫 : Sh.Num F} {B : ArtinSoluble.L.Base p} {𝔨 : GlobalChoices₂ B} (𝔬 : FieldChoices 𝔨 𝔫) (a a' : ℕ) {L M : Set (Pl 𝔫.K)}
  {A R G : Type} [CommRing A] [Algebra ℤ_[p] A] [Algebra (Witt p) A] [CommRing R] [Algebra ℤ_[p] R] [Algebra (Witt p) R] [CommGroup G] [Finite G] {cl : (Af 𝔫.K)ˣ →* G}

def cen : (B.PrimesAboveP F.K → (Z2 p)ˣ) →* (Af 𝔫.K)ˣ := letI := 𝔬.alg; .mk' 𝔬.𝔰.cen (Bd.CentralCharacter₄.cen_mul 𝔬.𝔰)
theorem continuous_cen : Continuous (cen 𝔬) := letI := 𝔬.alg; Bd.CentralCharacter₄.continuous_cen 𝔬.𝔰
theorem part_cen : ∀ z : (cen 𝔬).range, part (wild p 𝔫.K)ᶜ z.1 = 1 := letI := 𝔬.alg; (cen 𝔬).rangeRestrict_surjective.forall.2 (Bd.CentralCharacter₄.part_cen 𝔬.𝔰)
instance : CompactSpace (cen 𝔬).range := isCompact_iff_compactSpace.1 (isCompact_range (continuous_cen 𝔬))
variable (B F) in
abbrev CentreUnitPairs := B.PrimesAboveP F.K → (Z2 p)ˣ × (Z2 p)ˣ
def both {H : Type} [CommGroup H] (χ₁ χ₂ : (cen 𝔬).range →* H) : CentreUnitPairs F B →* H :=
  ((χ₁.comp (cen 𝔬).rangeRestrict).comp (.compLeft (.fst _ _) _) * (χ₂.comp (cen 𝔬).rangeRestrict).comp (.compLeft (.snd _ _) _))⁻¹
theorem both_apply {H : Type} [CommGroup H] (χ₁ χ₂ : (cen 𝔬).range →* H) (y) :
    both 𝔬 χ₁ χ₂ y = (χ₁ ((cen 𝔬).rangeRestrict (Prod.fst ∘ y)) * χ₂ ((cen 𝔬).rangeRestrict (Prod.snd ∘ y)))⁻¹ := rfl
def spot : CentreUnitPairs F B →* (cen 𝔬).range := both 𝔬 (powMonoidHom (a + 1)) (powMonoidHom (a' + 1))

theorem continuous_both {H : Type} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H] {χ₁ χ₂ : (cen 𝔬).range →* H} (a : Continuous χ₁) (b : Continuous χ₂) :
    Continuous (both 𝔬 χ₁ χ₂) := by
  have : Continuous (cen 𝔬).rangeRestrict := (continuous_cen 𝔬).subtype_mk _
  rw [funext (both_apply 𝔬 χ₁ χ₂)]; simp only [Function.comp_def]; fun_prop
theorem continuous_spot : Continuous fun y => (spot 𝔬 a a' y).1 := (continuous_both 𝔬 (continuous_pow _) (continuous_pow _)).subtype_val
theorem lc_both {H : Type} [CommGroup H] {χ₁ χ₂ : (cen 𝔬).range →* H} (a : IsLocallyConstant χ₁) (b : IsLocallyConstant χ₂) : IsLocallyConstant (both 𝔬 χ₁ χ₂) :=
  letI : TopologicalSpace H := ⊥; haveI := discreteTopology_bot H; (IsLocallyConstant.iff_continuous _).2 (continuous_both 𝔬 a.continuous b.continuous)

variable {𝔬} (τ : 𝔬.Cyc A) (τ' : 𝔬.Cyc R) {φ : A →+* R}

def cauchyKappaDistribution : Set (CentreUnitPairs F B) → LaurentRing₃ A := letI := 𝔬.alg; haveI := Fact.mk B.seven_le; kappaAll 𝔬.M (a + 1) (a' + 1) τ.1.𝔟 τ.1.s
theorem isUnitDist_kappaDist : IsUnitDist (cauchyKappaDistribution a a' τ) := letI := 𝔬.alg; haveI := Fact.mk B.seven_le
  isUnitDist_kappaAll (Q := 𝔨.Q) (F := 𝔬.M) (a := a + 1) (b := a' + 1) (𝔟 := τ.1.𝔟) (s := τ.1.s) (Bd.CentralCharacter₄.root 𝔬.𝔰 𝔫.X)

variable (𝔫 A) in
def tame (x : (Af 𝔫.K)ˣ) : LaurentRing₃ A := MC.Th.epsilonInfinity A (eps p .univ ℤ_[p] (part (wild p 𝔫.K)ᶜ x))

theorem zeta_tame {U} (h : Adm 𝔬 L M U) (nil : IsNilpotent (p : A)) (n) : IsZeta 𝔫.X M (MC.Th.chi τ) (MC.Th.ker τ n) (tame 𝔫 A) :=
  (congrArg _ (funext fun _ => if_pos trivial)).mp (Adm.isZeta nil (U := fun _ => True) ⟨h.lev, h.le, h.fin, h.X, MC.Th.cls_comp h.cls fun _ => True⟩ τ n)

section
variable (w : φ.comp (algebraMap (Witt p) A) = algebraMap _ R)
include w

theorem lmap_alg (x : PowerSeries (Witt p)) : lmap φ (algebraMap _ _ x) = algebraMap _ _ x := by
  change (HahnSeries.ofPowerSeries ℤ A (x.map (algebraMap _ A))).map φ = HahnSeries.ofPowerSeries ℤ R (x.map (algebraMap _ R))
  ext i; simp [PowerSeries.coeff_coe, ← w, apply_ite φ]

theorem lmap_tame : lmap φ ∘ tame 𝔫 A = tame 𝔫 R := funext fun _ => lmap_alg w _

theorem lmap_kappaDist {V} (h : IsClopen V) : lmap φ (cauchyKappaDistribution a a' τ V) = cauchyKappaDistribution a a' τ' V := by
  let := 𝔬.alg; have := Fact.mk B.seven_le
  have : IsLocalHom (AlgHom.id (Witt p) (PowerSeries (Witt p))) := ⟨fun _ => id⟩
  exact kappaAll_map 𝔬.M (a + 1) (a' + 1) (AlgHom.id _ _) (lmap φ) (lmap_alg w) 𝔨.Q (Bd.CentralCharacter₄.root 𝔬.𝔰 𝔫.X) τ.1.𝔟 τ'.1.𝔟 _
    (fun v u n => by rw [← τ.1.unit v u n, ← τ'.1.unit v u n, τ.2, τ'.2, lmap_alg w]) h

theorem lmap_ker {U} (h : Adm 𝔬 L M U) (nil : IsNilpotent (p : A)) (n) : IsZeta 𝔫.X M (MC.Th.chi τ') (lmap φ ∘ MC.Th.ker τ n ·) (tame 𝔫 R) ∧
    (zetaSite (n + 1) 𝔫.X M (MC.Th.chi τ')).IsExact ((lmap φ ∘ MC.Th.ker τ n ·) - MC.Th.ker τ' n) := by
  refine And.imp_left (fun (e : (lmap φ).toMonoidHom.comp (MC.Th.chi τ) = MC.Th.chi τ') => by rw [← e, ← lmap_tame w]; exact (zeta_tame τ h nil n).map _) ?_
  let := 𝔬.alg; have := Fact.mk B.seven_le
  have : IsLocalHom (AlgHom.id (Witt p) (PowerSeries (Witt p))) := ⟨fun _ => id⟩
  exact τ.1.ker_map (n + 1) 𝔫.X (AlgHom.id _ _) _ (lmap_alg w) τ'.1 rfl (fun _ _ => by rw [τ.2, τ'.2, lmap_alg w]) (𝔬.isGlobal nil τ h.fin h.X).1

theorem push_gop_eq_letter {U} (h : Adm 𝔬 L M U) (hc : IsClassFn M cl) (nil : IsNilpotent (p : A)) (n) (x : G × ℤ) : (idelicThetaOperator 𝔬 A n L M (cl · = x.1) (MC.LaurentRing₃.coeff x.2)).push φ L =
    letter 𝔫.X L M (tame 𝔫 R) cl (lmap φ ∘ MC.Th.ker (𝔬.nonempty_cyc A nil).some n ·) x := by
  have z := zeta_tame (𝔬.nonempty_cyc A nil).some h nil n
  rw [MC.Th.gop_eq_zop_ker nil, ← lmap_tame w, letter_map hc h.le z]
  exact MC.Th.push_zop_eq_zop_comp (zeta_cut hc z x.1) h.le _ φ le_rfl
end

theorem null_smul {R : Type} [CommRing R] {T U : Oper n R 𝔫.X L} (h : (T - U).Null) (r : R) : (r • T - r • U).Null := by simpa [smul_sub] using h.sandwich (r • 1) 1
theorem null_via {R : Type} [CommRing R] {T U V : Oper n R 𝔫.X L} (h : (T - V).Null) (k : (U - V).Null) : (T - U).Null := by
  simpa using h.add (k.sandwich (-1) 1)

variable (𝔬) in
theorem exists_rule : ∃ w : (Witt p)ˣ, ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] [Algebra (Witt p) A] (τ : 𝔬.Cyc A) b, IsNilpotent (p : A) →
    ∃ (u : ℤ_[p]ˣ) (c : ∀ N, [NeZero N] → Ker N N 𝔫.K (LaurentRing₃ A)), (∀ n, c (n + 1) = MC.Th.ker τ n) ∧ ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] (φ : LaurentRing₃ A →+* R) {L M U},
      Adm 𝔬 L M U → Sh.PatchedKunneth.BdRule (a + 1) (a' + 1) 𝔫.X b M (fun N _ => (φ ∘ c N ·)) (fun x => φ (tame 𝔫 A x)) (cen 𝔬) (fun V => φ (cauchyKappaDistribution a a' τ V))
        (φ (lC (algebraMap _ A u.1 * algebraMap _ A w.1))) := by
  let := 𝔬.alg; have := Fact.mk B.seven_le
  obtain ⟨w, u, H⟩ := Sh.PatchedKunneth.bdRule_theta (a + 1) (a' + 1) 𝔬.𝔰 𝔫.X
  refine ⟨w, fun A _ _ _ τ b nil => ?_⟩
  obtain ⟨e, H⟩ := H _ _ τ.1 b
  refine ⟨u b * e.map (Int.castRingHom ℤ_[p]).toMonoidHom, fun N _ => τ.1.ker 𝔫.X N, fun _ => rfl, fun R _ _ φ L M U h => ?_⟩
  have H := H R φ M (𝔬.isGlobal nil τ h.fin h.X)
  have al : algebraMap (PowerSeries (Witt p)) (LaurentRing₃ A) (algebraMap _ _ w.1) = lC (algebraMap _ A w.1) :=
    (congrArg (HahnSeries.ofPowerSeries ℤ A) (PowerSeries.map_C _ _)).trans (HahnSeries.ofPowerSeries_C _)
  rw [al, Algebra.smul_def, ← Bd.BoundaryCoefficients.map_padic nil (φ.comp lC)] at H
  rw [← show τ.1.tame = tame 𝔫 A from funext fun _ => τ.2 _]
  exact (congrArg _ (by simp [mul_assoc])).mp H

end ArtinAllFields.EF.Op.BoundaryOperators
