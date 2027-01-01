import ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.Main
import ArtinConjecture.SolubleLayers.SelmerGroups.Lines.GaloisNumbers
import ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Models
import ArtinConjecture.SolubleLayers.SelmerGroups.Representations.SelmerIdeal
noncomputable section
namespace ArtinSoluble.System
open Iwasawa Expansion IsLocalRing Lines Matrix MatRep
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {K : LimitField p} {A A' B ι ν σ : Type} [CommRing A] [CommRing A']
  [CommRing B] [Fintype ν] [DecidableEq ν] {S T : Set (Place p)}

abbrev univRep (V : MatRep K.toSubgroup ν A) (T : Set (Place p)) : MatRep K.toSubgroup ν (Iwasawa A (Cl K.toSubgroup T)) :=
  (V.map (algebraMap A _)).twist ((univChar A _).comp (toCl K.toSubgroup T).toMonoidHom)

theorem eval₂_charpolyRev (M : Matrix ν ν A) (j : A →+* B) (x : B) :
    M.charpolyRev.eval₂ j x = (1 - x • M.map j).det := by
  rw [charpolyRev, ← Polynomial.coe_eval₂RingHom, RingHom.map_det, map_sub, map_one]
  congr 2; ext a b
  change Polynomial.eval₂ j x (.X * .C (M a b)) = x * j (M a b)
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C]

open MvPowerSeries in
theorem isLineMat_deform {φ : Matrix ν ν B} {ℓ : ν → B} (h : IsLineMat 1 φ ℓ 0 0) (x y : σ) :
    IsLineMat ((1 + X x : MvPowerSeries σ B) • 1) ((1 - X y : MvPowerSeries σ B) • φ.map (C (σ := σ)))
      (C ∘ ℓ) (X x) (X y) := by
  obtain ⟨e, he, hu⟩ := h.exists_unit
  refine ⟨by rw [vecMul_smul, vecMul_one], by rw [vecMul_smul, (h.map (C (σ := σ))).vecMul_φ]; simp, C ∘ e,
    by rw [← RingHom.map_dotProduct, he, map_one], ?_⟩
  rw [isUnit_iff_isUnit_det, isUnit_iff_constantCoeff, RingHom.map_det, ← isUnit_iff_isUnit_det]
  convert hu using 1
  ext a b; simp [vecMulVec_apply, Matrix.one_apply]

variable [IsLocalRing A] [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A] {V : MatRep K.toSubgroup ν A}

theorem isRep_univRep (hV : V.IsRep A T) (hT : IsLevel K T) : (univRep V T).IsRep (Iwasawa A (Cl K.toSubgroup T)) T := by
  have : PComplete p A := .of_mem (maximalIdeal A) hV.p_mem
  have := zpFinite hT
  refine (hV.localHom (algebraMap A (Iwasawa A (Cl K.toSubgroup T)))).twist_cl (isCont_char_iff.2 fun n => ?_)
  obtain ⟨U, hU⟩ := adicCont_univChar (Cl K.toSubgroup T) (maximalIdeal A) hV.p_mem n
  rw [Iwasawa.maximalIdeal_eq]
  exact Filter.mem_of_superset U.mem_nhds_one hU

variable [IsLocalRing A'] [IsNoetherianRing A'] [IsAdicComplete (maximalIdeal A') A'] [IsLocalRing B] [Algebra A' B]
  [Fintype ι] [DecidableEq ι] {θ : System K.toSubgroup A} {Q : ι → Marked p} {W : MatRep K.toSubgroup ν B}
  {ℓ : ι → ν → B}

open MvPowerSeries in
theorem hasExpansion_selDet {Z : Set (Place p)} (hl : W.Lined A' E S Z Q ℓ) (hV : V.IsRep A (S ∪ primes K Q))
    (F : A →+* MvPowerSeries (ι ⊕ ι) B) (j : A →+* A') [IsLocalHom j]
    (hF : ∀ r, constantCoeff (F r) = algebraMap A' B (j r)) (hW : (V.map F).map constantCoeff = W)
    (hτ : ∀ i, V.map F (inK K (Q i).τ) = (1 + X (.inl i) : MvPowerSeries (ι ⊕ ι) B) • (W (inK K (Q i).τ)).map C)
    (hφ : ∀ i, V.map F (inK K (Q i).φ) = (1 - X (.inr i) : MvPowerSeries (ι ⊕ ι) B) • (W (inK K (Q i).φ)).map C)
    {r : MvPowerSeries (ι ⊕ ι) B} (hr : Associated r (F (V.selmerDetGenerator A (S ∪ primes K Q) (Z ∪ primes K Q)))) :
    ∃ u : Bˣ, HasExpansion constantCoeff r (fun i => X (.inl i)) (fun i => X (.inr i))
      fun J => u * W.galVec A' S Z Q ℓ (Charts.sel J) := by
  letI := F.toAlgebra
  have hρ : (V.map F).IsRep A (S ∪ primes K Q) := hV.map (Algebra.ofId A (MvPowerSeries (ι ⊕ ι) B))
  have hℓ : ∀ i, IsLineMat (V.map F (inK K (Q i).τ)) (V.map F (inK K (Q i).φ)) (C ∘ ℓ i) (X (.inl i)) (X (.inr i)) :=
    fun i => by
    rw [hτ, hφ, hl.rep.unr _ ⟨_, hl.new.not_mem i, by rw [inK_of_mem (hl.new.deep i).isTau.1.2]; exact (hl.new.deep i).isTau.1.1⟩,
      Matrix.map_one _ (map_zero _) (map_one _)]
    exact isLineMat_deform (hl.line i) _ _
  have hP : IsPrimeSet K (primes K Q) := isPrimeSet_iUnion _
  have bal : IsBalanced E K (S ∪ primes K Q) (Z ∪ primes K Q) := ⟨hl.bal.le, hl.bal.level.union hP,
    fun g hg w hw => hw.imp (hl.bal.stable g hg w) (hP.stable g hg w), hl.bal.lower.trans Set.subset_union_left,
    Set.union_subset (hl.bal.upper.trans (Set.diff_subset_diff_left Set.subset_union_left))
      (Set.subset_diff.2 ⟨Set.subset_union_right, Set.disjoint_iUnion_left.2 fun i =>
        ((disjoint_prime hl.bal.level.stable (hl.new.not_mem i)).mono_left (E.P_subset.trans hl.bal.level.pPlaces_subset)).symm⟩)⟩
  obtain ⟨M, hM⟩ := exists_isGalMat hl.odd hl.bal hρ hl.new hℓ
  have e := hM.selIdeal_eq hl.bal hρ hl.new hℓ
  rw [hV.selmerDetIdeal_map bal (.id A) F fun _ => rfl, ← hV.span_selDet bal, Ideal.map_span, Set.image_singleton] at e
  obtain ⟨v, rfl⟩ := (hr.trans (Fitting.associated_of_span_eq e)).symm
  have hM' := hM.map hl.bal hρ constantCoeff j hF
  simp only [hW, Function.comp_def, constantCoeff_C, constantCoeff_X] at hM'
  obtain ⟨u, hu⟩ := hl.galVec_eq hM'
  refine ⟨Units.map (constantCoeff (σ := ι ⊕ ι) (R := B)).toMonoidHom v * u⁻¹, ?_⟩
  rw [mul_comm]
  convert (HasExpansion.of_eq constantCoeff (c := fun J => M.vec (Charts.sel J)) (M.form_eq _ _)).mul_left v using 2
  rw [hu, GalMat.vec_map]; simp [mul_assoc]

variable {f : Iwasawa A (Cl K.toSubgroup S) →+* B}

open MvPowerSeries in
variable (Q f) in
structure IsChart (k : S ⊆ T) (F : Iwasawa A (Cl K.toSubgroup T) →+* MvPowerSeries (ι ⊕ ι) B) : Prop where
  const : ∀ r, constantCoeff (F r) = f (lower K.toSubgroup A k r)
  alg : ∀ a, F (algebraMap A _ a) = C (f (algebraMap A _ a))
  tau : ∀ i, F (Iwasawa.of A (cl K.toSubgroup T (Q i).τ)) = C (f (Iwasawa.of A (cl K.toSubgroup S (Q i).τ))) * (1 + X (.inl i))
  phi : ∀ i, F (Iwasawa.of A (cl K.toSubgroup T (Q i).φ)) = C (f (Iwasawa.of A (cl K.toSubgroup S (Q i).φ))) * (1 - X (.inr i))

end ArtinSoluble.System
