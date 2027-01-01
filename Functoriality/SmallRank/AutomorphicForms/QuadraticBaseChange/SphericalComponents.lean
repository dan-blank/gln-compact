import Functoriality.SmallRank.Statements.BaseChangeAndInduction.Part04
import Functoriality.SmallRank.Statements.BaseChangeAndInduction.Unitarity
import Functoriality.SmallRank.NumberFields.PlacesInExtensions.CyclicPrimeDegree
import Functoriality.SmallRank.PadicGroups.TransportOfStructure.Formal
import Functoriality.SmallRank.PadicGroups.TransportOfStructure.TwistsAndDuals
import Functoriality.SmallRank.PadicGroups.TransportOfStructure.WhittakerModels
import Functoriality.SmallRank.LFunctions.GammaFactors.ClassScalarProduct
import Functoriality.SmallRank.PadicGroups.TransportOfStructure.Classes
import Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.UnramifiedCharacters
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.QuadraticBaseChangeDatum
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)

variable {k k' : Fld} [NumberField k] [NumberField k']

theorem pullNu {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {e : (ptV k v).K ≃+* (ptV k' w).K}
    (hs : IsSplitCompletionIso (incl h) v w e) (hf : fd h w = 1) (z : ℂ) :
    pull e.symm.toRingHom (ch (nu (ptV k v) z)) = ch (nu (ptV k' w) z) := by
  rw [pull_character_class, nu_pull (splE_incl hs hf).symm]

theorem unitary_singleton_cusp₂ {n : ℕ} {π : Cusp k (Fin n)} (h : 0 < n) (hu : π.Unitary) : AutomorphicTensorProduct.Unit {cf π h} := fun a ha => by
  rw [Multiset.mem_singleton] at ha; subst ha; exact hu

theorem card_le_isobaricInner_self (A : Isob k) : A.card ≤ ipI A A := by
  unfold ipI
  calc A.card = (A.map fun _ => 1).sum := by simp
    _ ≤ (A.map fun a => A.count a).sum :=
      Multiset.sum_map_le_sum_map _ _ fun a ha => Multiset.one_le_count_iff_mem.2 ha

theorem eq_singleton_of_inner_le_one {A : Isob k} (h1 : ipI A A ≤ 1) (h2 : rank A = 2) :
    ∃ π : Cusp k (Fin 2), A = {cf π two_pos} := by
  have hc : A.card ≤ 1 := (card_le_isobaricInner_self A).trans h1
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hc with h | h
  · rw [Multiset.card_eq_zero.1 h] at h2; simp [rank] at h2
  · obtain ⟨a, rfl⟩ := Multiset.card_eq_one.1 h
    obtain ⟨⟨n, π⟩, hn⟩ := a
    simp [rank] at h2
    subst h2
    exact ⟨π, rfl⟩

theorem re_lt_half {q : ℝ} (hq : 1 < q) {z : ℂ} (h1 : ‖((q : ℂ) ^ (-z))‖ ^ 2 < q)
    (h2 : ‖((q : ℂ) ^ (-z))⁻¹‖ ^ 2 < q) : |z.re| < 1 / 2 := by
  have hq0 : 0 < q := by linarith
  have e : ‖((q : ℂ) ^ (-z))‖ = q ^ (-z.re) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0]; simp
  rw [norm_inv, e] at h2; rw [e] at h1
  have a1 : (q ^ (-z.re)) ^ 2 = q ^ (-2 * z.re) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; ring_nf
  have a2 : ((q ^ (-z.re))⁻¹) ^ 2 = q ^ (2 * z.re) := by
    rw [← Real.rpow_neg hq0.le, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; ring_nf
  rw [a1] at h1; rw [a2] at h2
  have b1 := (Real.rpow_lt_rpow_left_iff hq).1 (by simpa using h1 : q ^ (-2 * z.re) < q ^ (1:ℝ))
  have b2 := (Real.rpow_lt_rpow_left_iff hq).1 (by simpa using h2 : q ^ (2 * z.re) < q ^ (1:ℝ))
  rw [abs_lt]; constructor <;> linarith


theorem sph_supp (hG : Glob) (hE : LocalExponentBounds) {π : Cusp k (Fin 2)} (hu : π.Unitary) {v : AutomorphicTensorProduct.Pl k} (hs : (π.loc v).Sph) :
    ∃ Z : Multiset ℂ, supp (localComponentClass π v) = Z.map (fun z => ch (nu (ptV k v) z)) ∧ (∀ z ∈ Z, |z.re| < 1 / 2) ∧
      sat (π.loc v) = Z.map fun z => (SymplecticTransfer.qv v : ℂ) ^ (-z) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h10, -⟩ := hG k 2 π v two_pos
  obtain ⟨-, Z, hZ1, hZ2⟩ := h10 hs
  refine ⟨Z, hZ2, fun z hz => ?_, hZ1⟩
  have hb := ((hE k 2 π v two_pos hu).1 hs).1
  have := hb _ (by rw [hZ1]; exact Multiset.mem_map_of_mem _ hz)
  exact re_lt_half (SymplecticTransfer.one_lt_residueCard₇ v) this.1 this.2

theorem sph_of_supp (hG : Glob) {π' : Cusp k' (Fin 2)} {w : AutomorphicTensorProduct.Pl k'} {Z : Multiset ℂ} (hb : ∀ z ∈ Z, |z.re| < 1 / 2)
    (h : supp (localComponentClass π' w) = Z.map (fun z => ch (nu (ptV k' w) z))) : (π'.loc w).Sph := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, -, -⟩ := hG k' 2 π' w two_pos
  refine (h11 Z h fun z hz z' hz' => ?_).1
  have a := abs_lt.1 (hb z hz); have b := abs_lt.1 (hb z' hz')
  rw [Complex.sub_re, abs_lt]; constructor <;> linarith [a.1, a.2, b.1, b.2]

theorem sph_lift (hG : Glob) (hE : LocalExponentBounds) (hN : WeakLiftNonSplitProperties) (hP : AutomorphicTensorProduct.Places) {s σ η}
    (C : CycExt k k' 2 s σ η) {π : Cusp k (Fin 2)} {π' : Cusp k' (Fin 2)} (hu : π.Unitary) (hu' : π'.Unitary)
    (hW : WBC C.le {cf π two_pos} {cf π' two_pos}) (hX : IsExactAtSplitPlaces C.le {cf π two_pos} {cf π' two_pos})
    (w : AutomorphicTensorProduct.Pl k') (hs : (π.loc (und C.le w)).Sph) : (π'.loc w).Sph := by
  obtain ⟨Z, hZ, hb, -⟩ := sph_supp hG hE hu hs
  apply sph_of_supp hG hb
  by_cases hsp : SplitIn C.le (und C.le w)
  · obtain ⟨e, he⟩ := exists_isSplitCompletionIso_of_splitIn hP C Nat.prime_two rfl hsp
    have h1 := hX _ _ e he
    simp only [isobaricSupport, Multiset.singleton_bind] at h1
    rw [h1, hZ, Multiset.map_map]
    exact Multiset.map_congr rfl fun z _ => pullNu he (fd_split hP C Nat.prime_two rfl hsp) z
  · obtain ⟨w', hw'⟩ := (not_splitIn_iff_placesOver_eq_singleton hP C Nat.prime_two _).1 hsp
    have hww : w' = w := by
      have : w ∈ ov C.le (und C.le w) := mem_placesOver₆.2 rfl
      rw [hw', Finset.mem_singleton] at this; exact this.symm
    subst hww
    have hL := ((hN k k' 2 s σ η C Nat.prime_two _ w' hw').1 {cf π two_pos} {cf π' two_pos}
      (unitary_singleton_cusp₂ two_pos hu) (unitary_singleton_cusp₂ two_pos hu') hW).1
    simp only [isobaricSupport, Multiset.singleton_bind] at hL
    have hPS : PS (supp (localComponentClass π (und C.le w'))) := by
      rw [hZ]; intro a ha; obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 ha; exact dim_charClass (nu_cont z)
    obtain ⟨X, -, h1, h2⟩ := hL hPS
    rw [hZ, show Z.map (fun z => ch (nu (ptV k (und C.le w')) z)) =
      (Z.map fun z => nu (ptV k (und C.le w')) z).map ch by rw [Multiset.map_map]; rfl] at h1
    have hX' := Multiset.map_injective charClass_injective h1
    rw [h2, ← hX', Multiset.map_map]
    exact Multiset.map_congr rfl fun z _ => by simp only [Function.comp, characterCompNorm_nu rfl z]

theorem tw_ne (hG : Glob) (hE : LocalExponentBounds) {π : Cusp k (Fin 2)} (hu : π.Unitary) {η : Hecke k} {v : AutomorphicTensorProduct.Pl k}
    (hs : (π.loc v).Sph) (hη : ∀ z, lch η v ≠ nu (ptV k v) z) : cf (π.tw η) two_pos ≠ cf π two_pos := by
  intro h
  have h' : π.tw η = π := eq_of_heq (Sigma.mk.inj_iff.1 (Subtype.ext_iff.1 h)).2
  obtain ⟨Z, hZ, -, -⟩ := sph_supp hG hE hu hs
  obtain ⟨-, -, -, hdm, -, -, -, h8, -⟩ := hG k 2 π v two_pos
  have e1 : tw (lch η v) (localComponentClass π v) = localComponentClass π v := by rw [← (h8 η).1, h']
  have hdm' : 0 < dm (localComponentClass π v) := by rw [hdm]; norm_num
  have e2 := supp_tw (continuous_heckeChar_localChar η v) hdm'
  rw [e1, hZ, Multiset.map_map] at e2
  have hne : Z ≠ 0 := by
    intro h0; have := rk_supp hdm'; rw [hZ, h0, hdm] at this; simp [rk] at this
  obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hne
  have hm : (tw (lch η v) ∘ fun z => ch (nu (ptV k v) z)) z ∈ Z.map (fun z => ch (nu (ptV k v) z)) := by
    rw [e2]; exact Multiset.mem_map_of_mem _ hz
  obtain ⟨z', -, hz'⟩ := Multiset.mem_map.1 hm
  simp only [Function.comp, twist_charClass] at hz'
  have e3 := charClass_injective hz'
  apply hη (z' - z)
  rw [sub_eq_add_neg, nu_add, nu_neg, e3]; exact (mul_inv_cancel_right (lch η v) (nu (ptV k v) z)).symm

theorem baseChange_eq_singleton_of_ramified (hP1 : P1) (hG : Glob) (hE : LocalExponentBounds) (hWO : WeakLiftFormalProperties) {s σ η} (C : CycExt k k' 2 s σ η)
    {π : Cusp k (Fin 2)} (hu : π.Unitary) {A' : Isob k'} (hA' : AutomorphicTensorProduct.Unit A') (hW : WBC C.le {cf π two_pos} A')
    {v : AutomorphicTensorProduct.Pl k} (hs : (π.loc v).Sph) (hη : ∀ z, lch η v ≠ nu (ptV k v) z) :
    ∃ π' : Cusp k' (Fin 2), A' = {cf π' two_pos} := by
  have hip := (((hP1 k k' 2 s σ η C Nat.prime_two {cf π two_pos} {cf π two_pos} A' A' (unitary_singleton_cusp₂ two_pos hu)
    (unitary_singleton_cusp₂ two_pos hu) hA' hA').1 hW).2.2.1 hW)
  have hr : rank A' = 2 := by
    have := ((hWO k k' C.le {cf π two_pos} {cf π two_pos} A' A').2 hW).2.1
    rw [this]; simp [rank]
  apply eq_singleton_of_inner_le_one _ hr
  rw [hip]
  have hne := tw_ne hG hE hu hs (η := η.pow ((1 : ℕ) : ℤ)) (by intro z; rw [localCharacter_npow]; convert hη z using 1; exact pow_one (M := Chr (ptV k v)) _)
  simp only [ipI, twistOrbitSum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, twI, Multiset.map_singleton,
    Multiset.sum_singleton, Multiset.count_add, Multiset.count_singleton]
  rw [if_neg (Ne.symm hne)]
  split_ifs <;> simp
end BaseChangeAndInduction.QuadraticBaseChangeDatum
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.QuadraticBaseChangeDatum
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)

def SplitInf : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] (s : G) (σ : k' ≃+* k') (η : Hecke k)
  (C : CycExt k k' 2 s σ η), {v | SplitIn C.le v}.Infinite

def QuadraticLiftFromSplitPlace : Prop := QuadraticExtensionWithCharacter fun k _ _ _ _ _ _ C => ∀ (π : Cusp k (Fin 2)) (e : ℕ) (u₁ u₂ : ℂ), π.Unitary →
  RankinSelbergTheory.MaassInf π e u₁ u₂ → |(u₁ - u₂).re| < 1 → (∀ v, ¬ SplitIn C.le v → (π.loc v).Sph) →
  ∀ v₀, SplitIn C.le v₀ → (π.loc v₀).Sph → ∃ A' : Isob _, AutomorphicTensorProduct.Unit A' ∧ WBC C.le {cf π two_pos} A' ∧
    ∀ v w e, v ≠ v₀ → IsSplitCompletionIso (incl C.le) v w e → isobaricSupport A' w = (isobaricSupport {cf π two_pos} v).map (pull e.symm.toRingHom)

end BaseChangeAndInduction.QuadraticBaseChangeDatum
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.QuadraticBaseChangeDatum
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)

def SplitImaginaryQuadraticTowerExists : Prop := ∀ R : Finset (AutomorphicTensorProduct.Pl MaassForm.RatAsTotallyRealField.K), ∃ (E₀ E : Fld) (_ : NumberField E₀) (_ : NumberField E) (_ : IsCMField E)
  (s : G) (σ : E₀ ≃+* E₀) (η : Hecke MaassForm.RatAsTotallyRealField.K) (s' : G) (σ' : E ≃+* E) (η' : Hecke E₀)
  (C₀ : CycExt MaassForm.RatAsTotallyRealField.K E₀ 2 s σ η) (C : CycExt E₀ E 2 s' σ' η'),
  IsTotallyComplex E₀ ∧ IsTotallyComplex E ∧ Fintype.card (InfinitePlace MaassForm.RatAsTotallyRealField.K) = 1 ∧
  Fintype.card (InfinitePlace E₀) = 1 ∧ Base E ∧
  (∀ v ∈ R, SplitIn C₀.le v ∧ ∀ w₀, und C₀.le w₀ = v → SplitIn C.le w₀ ∧ ∀ w, und C.le w = w₀ → Split w) ∧
  (∃ v ∉ R, ∀ z, lch η v ≠ nu (ptV _ v) z) ∧ (∃ w₀ : AutomorphicTensorProduct.Pl E₀, und C₀.le w₀ ∉ R ∧ ∀ z, lch η' w₀ ≠ nu (ptV _ w₀) z)

variable {k k' : Fld} [NumberField k] [NumberField k']

end BaseChangeAndInduction.QuadraticBaseChangeDatum
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.QuadraticBaseChangeDatum
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)

variable {k k' : Fld} [NumberField k] [NumberField k']

def chars (π : Cusp k (Fin 2)) (v : AutomorphicTensorProduct.Pl k) : Multiset (Chr (ptV k v)) :=
  if hX : ∃ X : Multiset (Chr (ptV k v)), (∀ χ ∈ X, Continuous χ) ∧ supp (localComponentClass π v) = X.map ch then hX.choose else 0

def TwistedBaseChangeLocalDatum (h : k ≤ k') (π : Cusp k (Fin 2)) (θ : Hecke k') (w : AutomorphicTensorProduct.Pl k') : Multiset (Cl (ptV k' w)) :=
  if (π.loc (und h w)).Sph then (chars π (und h w)).map fun χ => ch (lch θ w * cN h w χ)
  else if hs : ∃ e, IsSplitCompletionIso (incl h) (und h w) w e then {tw (lch θ w) (pull hs.choose.symm.toRingHom (localComponentClass π (und h w)))}
  else 0

theorem chars_eq {π : Cusp k (Fin 2)} {v : AutomorphicTensorProduct.Pl k} {Z : Multiset ℂ}
    (hZ : supp (localComponentClass π v) = Z.map (fun z => ch (nu (ptV k v) z))) : chars π v = Z.map fun z => nu (ptV k v) z := by
  have e : supp (localComponentClass π v) = (Z.map fun z => nu (ptV k v) z).map ch := by rw [hZ, Multiset.map_map]; rfl
  have hX : ∃ X : Multiset (Chr (ptV k v)), (∀ χ ∈ X, Continuous χ) ∧ supp (localComponentClass π v) = X.map ch :=
    ⟨_, fun χ hχ => by obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hχ; exact nu_cont z, e⟩
  rw [chars, dif_pos hX]
  exact Multiset.map_injective charClass_injective (hX.choose_spec.2.symm.trans e)

theorem Dw_eq_singleton_of_split {h : k ≤ k'} {π : Cusp k (Fin 2)} {θ : Hecke k'} {w : AutomorphicTensorProduct.Pl k'}
    (hn : ¬ (π.loc (und h w)).Sph) {e : (ptV k (und h w)).K ≃+* (ptV k' w).K} (hs : IsSplitCompletionIso (incl h) (und h w) w e)
    (hu : ∀ e', IsSplitCompletionIso (incl h) (und h w) w e' → e' = e) :
    TwistedBaseChangeLocalDatum h π θ w = {tw (lch θ w) (pull e.symm.toRingHom (localComponentClass π (und h w)))} := by
  have hx : ∃ e, IsSplitCompletionIso (incl h) (und h w) w e := ⟨e, hs⟩
  rw [TwistedBaseChangeLocalDatum, if_neg hn, dif_pos hx, hu _ hx.choose_spec]

theorem Dw_eq_map_of_supp_eq_unramified {h : k ≤ k'} {π : Cusp k (Fin 2)} {θ : Hecke k'} {w : AutomorphicTensorProduct.Pl k'}
    (hs : (π.loc (und h w)).Sph) {Z : Multiset ℂ}
    (hZ : supp (localComponentClass π (und h w)) = Z.map (fun z => ch (nu (ptV k (und h w)) z))) :
    TwistedBaseChangeLocalDatum h π θ w = Z.map fun z => ch (lch θ w * nu (ptV k' w) z) := by
  rw [TwistedBaseChangeLocalDatum, if_pos hs, chars_eq hZ, Multiset.map_map]
  exact Multiset.map_congr rfl fun z _ => by simp only [Function.comp, characterCompNorm_nu rfl]

theorem le_map {α β : Type*} {f : α → β} {S : Multiset β} {Z : Multiset α} (h : S ≤ Z.map f) :
    ∃ Z' ≤ Z, S = Z'.map f := by
  induction Z using Multiset.induction_on generalizing S with
  | empty => exact ⟨0, le_rfl, by simpa using h⟩
  | cons a Z ih =>
    by_cases ha : f a ∈ S
    · obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem ha
      rw [Multiset.map_cons, Multiset.cons_le_cons_iff] at h
      obtain ⟨Z', h1, rfl⟩ := ih h
      exact ⟨a ::ₘ Z', Multiset.cons_le_cons _ h1, by simp⟩
    · rw [Multiset.map_cons] at h
      have : S ≤ Z.map f := (Multiset.le_cons_of_notMem ha).1 h
      obtain ⟨Z', h1, rfl⟩ := ih this
      exact ⟨Z', h1.trans (Multiset.le_cons_self _ _), rfl⟩
end BaseChangeAndInduction.QuadraticBaseChangeDatum
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.QuadraticBaseChangeDatum
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)

variable {k k' : Fld} [NumberField k] [NumberField k']

theorem isobaricSupport_twist₂ (hG : Glob) (χ : Hecke k) (A : Isob k) (w : AutomorphicTensorProduct.Pl k) :
    isobaricSupport (twI χ A) w = (isobaricSupport A w).map (tw (lch χ w)) := by
  simp only [isobaricSupport, twI, Multiset.bind_map, Multiset.map_bind]
  refine Multiset.bind_congr fun b _ => ?_
  obtain ⟨-, -, -, hdm, -, -, -, h8, -⟩ := hG k b.rk b.f w b.2
  show supp (localComponentClass (b.f.tw χ) w) = _
  rw [(h8 χ).1, supp_tw (continuous_heckeChar_localChar χ w) (by rw [hdm]; exact b.2)]

def satOf (w : AutomorphicTensorProduct.Pl k) (a : Cl (ptV k w)) : ℂ :=
  if h : ∃ z, a = ch (nu (ptV k w) z) then ((SymplecticTransfer.qv w : ℝ) : ℂ) ^ (-h.choose) else 0

theorem satOf_nu (w : AutomorphicTensorProduct.Pl k) (z : ℂ) : satOf w (ch (nu (ptV k w) z)) = ((SymplecticTransfer.qv w : ℝ) : ℂ) ^ (-z) := by
  have h : ∃ z', ch (nu (ptV k w) z) = ch (nu (ptV k w) z') := ⟨z, rfl⟩
  rw [satOf, dif_pos h]
  have e := charClass_injective h.choose_spec
  have := congrArg (fun χ : Chr (ptV k w) => (χ (SymplecticTransfer.unif (ptV k w).v) : ℂ)) e
  simp only [BaseChangeAndInduction.QuadraticBaseChangeDatum.nu_unif] at this
  exact this.symm

theorem spherical_and_satake_of_unramified_support (hG : Glob) {A : Isob k} {w : AutomorphicTensorProduct.Pl k} {Z : Multiset ℂ} (hb : ∀ z ∈ Z, |z.re| < 1 / 2)
    (h : isobaricSupport A w = Z.map (fun z => ch (nu (ptV k w) z))) :
    SphI A w ∧ satI A w = Z.map fun z => ((SymplecticTransfer.qv w : ℝ) : ℂ) ^ (-z) := by
  have mem : ∀ b ∈ A, (b.f.loc w).Sph ∧ sat (b.f.loc w) = (supp (localComponentClass b.f w)).map (satOf w) := by
    intro b hb'
    have hle : supp (localComponentClass b.f w) ≤ Z.map (fun z => ch (nu (ptV k w) z)) := by
      rw [← h, isobaricSupport]; exact Multiset.le_bind _ hb'
    obtain ⟨Z', hZ', e⟩ := le_map hle
    obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, -, -⟩ := hG k b.rk b.f w b.2
    have hb' : ∀ z ∈ Z', |z.re| < 1 / 2 := fun z hz => hb z (Multiset.mem_of_le hZ' hz)
    obtain ⟨s1, s2⟩ := h11 Z' e fun z hz z' hz' => by
      have a := abs_lt.1 (hb' z hz); have c := abs_lt.1 (hb' z' hz')
      rw [Complex.sub_re, abs_lt]; constructor <;> linarith [a.1, a.2, c.1, c.2]
    refine ⟨s1, ?_⟩
    rw [s2, e, Multiset.map_map]
    exact Multiset.map_congr rfl fun z _ => (satOf_nu w z).symm
  refine ⟨fun b hb' => (mem b hb').1, ?_⟩
  rw [satI, Multiset.bind_congr fun b hb' => (mem b hb').2, ← Multiset.map_bind, ← isobaricSupport, h, Multiset.map_map]
  exact Multiset.map_congr rfl fun z _ => satOf_nu w z

theorem cpow_fd {q : ℝ} (hq : 0 < q) (n : ℕ) (z : ℂ) : (((q : ℂ) ^ (-z)) ^ n) = (((q ^ n : ℝ) : ℂ) ^ (-z)) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hq.ne'), Complex.cpow_def_of_ne_zero
    (by exact_mod_cast (pow_pos hq n).ne'), ← Complex.exp_nat_mul, Complex.ofReal_pow]
  congr 1
  rw [← Complex.ofReal_pow, ← Complex.ofReal_log (pow_pos hq n).le, Real.log_pow, Complex.ofReal_mul,
    Complex.ofReal_log hq.le]; push_cast; ring
end BaseChangeAndInduction.QuadraticBaseChangeDatum
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.QuadraticBaseChangeDatum
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)

variable {k k' : Fld} [NumberField k] [NumberField k']

theorem localChar_inv (θ : Hecke k') (w : AutomorphicTensorProduct.Pl k') : lch (θ.pow (-1)) w = (lch θ w)⁻¹ := by
  rw [localCharacter_zpow]; exact zpow_neg_one (lch θ w)

theorem supp_out_split (hG : Glob) {h : k ≤ k'} {π : Cusp k (Fin 2)} {θ : Hecke k'} {A : Isob k'} {w : AutomorphicTensorProduct.Pl k'}
    (hn : ¬ (π.loc (und h w)).Sph) {e : (ptV k (und h w)).K ≃+* (ptV k' w).K} (hs : IsSplitCompletionIso (incl h) (und h w) w e) (hf : fd h w = 1)
    (hu : ∀ e', IsSplitCompletionIso (incl h) (und h w) w e' → e' = e) (hA : isobaricSupport A w = (TwistedBaseChangeLocalDatum h π θ w).bind supp) :
    isobaricSupport (twI (θ.pow (-1)) A) w = (supp (localComponentClass π (und h w))).map (pull e.symm.toRingHom) := by
  have tp := (splE_incl hs hf).symm
  have hdm : 0 < dm (localComponentClass π (und h w)) := by
    obtain ⟨-, -, -, hdm, -⟩ := hG k 2 π (und h w) two_pos; rw [hdm]; norm_num
  rw [isobaricSupport_twist₂ hG, hA, Dw_eq_singleton_of_split hn hs hu, Multiset.singleton_bind, localChar_inv,
    supp_tw (continuous_heckeChar_localChar θ w) (by rw [rank_pull_class tp]; exact hdm), supp_pull tp hdm, Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun a _ => tw_inv (lch θ w) _

theorem supp_out_sph (hG : Glob) {h : k ≤ k'} {π : Cusp k (Fin 2)} {θ : Hecke k'} {A : Isob k'} {w : AutomorphicTensorProduct.Pl k'}
    (hs : (π.loc (und h w)).Sph) {Z : Multiset ℂ}
    (hZ : supp (localComponentClass π (und h w)) = Z.map (fun z => ch (nu (ptV k (und h w)) z)))
    (hA : isobaricSupport A w = (TwistedBaseChangeLocalDatum h π θ w).bind supp) :
    isobaricSupport (twI (θ.pow (-1)) A) w = Z.map (fun z => ch (nu (ptV k' w) z)) := by
  have hc : ∀ z, Continuous (lch θ w * nu (ptV k' w) z) := fun z => by
    show Continuous fun u => (lch θ w) u * (nu (ptV k' w) z) u
    exact (continuous_heckeChar_localChar θ w).mul (nu_cont z)
  rw [isobaricSupport_twist₂ hG, hA, Dw_eq_map_of_supp_eq_unramified hs hZ, localChar_inv, Multiset.bind_map,
    Multiset.bind_congr (g := fun z => {ch (lch θ w * nu (ptV k' w) z)}) fun z _ => (cuspidal_charClass (hc z)).supp,
    Multiset.bind_singleton, Multiset.map_map]
  refine Multiset.map_congr rfl fun z _ => ?_
  simp only [Function.comp, twist_charClass]
  congr 1
  exact inv_mul_cancel_left (lch θ w) (nu (ptV k' w) z)

theorem out_step (hG : Glob) (hE : LocalExponentBounds) (hUW : WeakLiftUnitarity) {s σ η} (C : CycExt k k' 2 s σ η)
    (hU : ∀ v w e e', IsSplitCompletionIso (incl C.le) v w e → IsSplitCompletionIso (incl C.le) v w e' → e' = e)
    (hF1 : ∀ v w e, IsSplitCompletionIso (incl C.le) v w e → fd C.le w = 1)
    {π : Cusp k (Fin 2)} (hu : π.Unitary) (hns : ∀ v, ¬ SplitIn C.le v → (π.loc v).Sph)
    {θ : Hecke k'} {S : Finset (AutomorphicTensorProduct.Pl k')} {A : Isob k'} (hA : ∀ w ∉ S, isobaricSupport A w = (TwistedBaseChangeLocalDatum C.le π θ w).bind supp) :
    AutomorphicTensorProduct.Unit (twI (θ.pow (-1)) A) ∧ WBC C.le {cf π two_pos} (twI (θ.pow (-1)) A) ∧
    ∀ v w e, (∀ w' ∈ S, und C.le w' ≠ v) → IsSplitCompletionIso (incl C.le) v w e →
      isobaricSupport (twI (θ.pow (-1)) A) w = (isobaricSupport {cf π two_pos} v).map (pull e.symm.toRingHom) := by
  have hae : ∀ᶠ u in cofinite, (π.loc u).Sph := by
    by_cases hne : Nonempty (AutomorphicTensorProduct.Pl k)
    · obtain ⟨v⟩ := hne
      exact (hG _ 2 π v two_pos).2.2.2.2.2.2.2.2.2.2.2.2
    · exact Filter.Eventually.of_forall fun x => (hne ⟨x⟩).elim
  have hW : WBC C.le {cf π two_pos} (twI (θ.pow (-1)) A) := by
    have h1 : ∀ᶠ w in cofinite, w ∉ S := Filter.eventually_cofinite.2 (by simpa using S.finite_toSet)
    filter_upwards [h1, eventually_placeUnder (h := C.le) hae] with w hwS hsph
    obtain ⟨Z, hZ, hb, hsat⟩ := sph_supp hG hE hu hsph
    have hsupp : isobaricSupport (twI (θ.pow (-1)) A) w = Z.map (fun z => ch (nu (ptV k' w) z)) :=
      supp_out_sph hG hsph hZ (hA w hwS)
    rw [(spherical_and_satake_of_unramified_support hG hb hsupp).2]
    simp only [satI, Multiset.singleton_bind]
    rw [hsat, Multiset.map_map]
    refine Multiset.map_congr rfl fun z _ => ?_
    simp only [Function.comp]
    rw [cpow_fd (SymplecticTransfer.residueCard_pos₃ _), ← qv_eq_qv_placeUnder_pow_residueDegree]
  refine ⟨(hUW k k' 2 s σ η C Nat.prime_two {cf π two_pos} _).1 (unitary_singleton_cusp₂ two_pos hu) hW, hW, ?_⟩
  intro v w e hS hs
  obtain rfl : und C.le w = v := placeUnder_eq_of_splE hs
  have hwS : w ∉ S := fun h => hS w h rfl
  simp only [isobaricSupport, Multiset.singleton_bind]
  by_cases hsph : (π.loc (und C.le w)).Sph
  · obtain ⟨Z, hZ, -, -⟩ := sph_supp hG hE hu hsph
    have hf := hF1 _ _ _ hs
    change isobaricSupport (twI (θ.pow (-1)) A) w = _
    rw [supp_out_sph hG hsph hZ (hA w hwS), hZ, Multiset.map_map]
    exact Multiset.map_congr rfl fun z _ => (pullNu hs hf z).symm
  · exact supp_out_split hG hsph hs (hF1 _ _ _ hs) (fun e' h' => hU _ _ _ _ hs h') (hA w hwS)
end BaseChangeAndInduction.QuadraticBaseChangeDatum
end
end
section
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.QuadraticBaseChangeDatum
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)

variable [Fact AutomorphicRepresentationsGL.CharCusp]

def ThetaEx : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] (s : G) (σ : k' ≃+* k') (η : Hecke k)
  (C : CycExt k k' 2 s σ η) (v₀ : AutomorphicTensorProduct.Pl k), SplitIn C.le v₀ → ∃ (w₀ w₀' : AutomorphicTensorProduct.Pl k') (θ : Hecke k'),
    und C.le w₀ = v₀ ∧ und C.le w₀' = v₀ ∧ w₀ ≠ w₀' ∧ UH θ ∧ (∀ w z, θ.co w z = 1) ∧
    (∀ᶠ w in cofinite, ∃ z, lch θ w = nu (ptV k' w) z) ∧ (∀ z, lch θ w₀ ≠ nu (ptV k' w₀) z) ∧
    (∀ z, lch θ w₀' ≠ nu (ptV k' w₀') z) ∧ ∀ μ : Hecke k', UH μ → μ.Unr w₀ → μ.Unr w₀' →
      cf ((θ.hmul μ).cusp.cj σ) one_pos ≠ cf (θ.hmul μ).cusp one_pos

def datumCentralCharacter {k k' : Fld} [NumberField k] [NumberField k'] (h : k ≤ k') (ω : Hecke k) (θ : Hecke k') : Hecke k' :=
  (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h ω).hmul (θ.pow 2)

def TwistedDatumWellFormed : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] (s : G) (σ : k' ≃+* k') (η : Hecke k)
  (C : CycExt k k' 2 s σ η) (π : Cusp k (Fin 2)) (θ : Hecke k') (ω : Hecke k) (S : Finset (AutomorphicTensorProduct.Pl k')), π.Unitary →
  (∀ v, ¬ SplitIn C.le v → (π.loc v).Sph) → UH θ → (∀ v, cc (localComponentClass π v) = lch ω v) →
  (∀ᶠ w in cofinite, ∃ z, lch θ w = nu (ptV k' w) z) → ∃ φ : CD S 2, φ.D = TwistedBaseChangeLocalDatum C.le π θ ∧
    ∀ w ∉ S, IrrM (ψv w) (φ.D w) ∧ ccM ((φ.D w).bind supp) = lch (datumCentralCharacter C.le ω θ) w

def datumArchGammaFactor (u₁ u₂ : ℂ) {k : Fld} [NumberField k] (_ : CP k) (l : ℤ) (t : ℝ) (s : ℂ) : ℂ :=
  gC (0 + l) (u₁ + t * I) s * gC (0 + l) (u₂ + t * I) s

end BaseChangeAndInduction.QuadraticBaseChangeDatum
end
end
section
open NumberField Matrix Filter Topology
open scoped ContDiff Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.ThetaCharacterExistence
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicRepresentationsGL.Loc
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open BaseChangeAndInduction.QuadraticBaseChangeDatum
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open SymplecticTransfer (rt)

section loc
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {H : Type} [Group H] {V : Submodule ℂ (H → ℂ)}
theorem ccn {j : GL (Fin n) 𝕜 →* H} {χ : Fin n → 𝕜 → ℂ} (c : 𝕜 →* ℂ) (s : ContDiffOn ℝ ∞ c {x | x ≠ 0})
    (e0 : ∀ y : 𝕜ˣ, ∏ a, χ a y = c y) (om : 𝕜ˣ →* ℂ)
    (hV : ∀ φ ∈ V, ∀ z g, φ (g * j (GeneralLinearGroup.scalar _ z)) = om z * φ g)
    (h : ∃ P ≤ Submodule.span ℂ (principalSeriesKFinite χ), IsGK P ∧ Maps j P V) :
    (∀ (z : 𝕜) (y : 𝕜ˣ), y.val = NormedSpace.exp z → om y = c y) ∧ om (-1) = c (-1) := by
  obtain ⟨P, a, -, T, t1, f, hf, t2⟩ := h
  obtain ⟨g, hg⟩ := Function.ne_iff.1 t2
  refine ⟨fun z y hy => ?_, ?_⟩
  · let u : ℝ → 𝕜ˣ := fun t => (NormedSpace.isUnit_exp (t • z)).unit
    have uv : ∀ t, (u t).val = NormedSpace.exp (t • z) := fun t => rfl
    have u1 : ∀ s t, u (s + t) = u s * u t := fun s t => Units.ext (by
      rw [Units.val_mul, uv, uv, uv, add_smul, NormedSpace.exp_add])
    have u0 : u 0 = 1 := Units.ext (by simp [uv])
    have e : ∀ t, matrixExpGL (diagonal fun _ : Fin n => z) t = GeneralLinearGroup.scalar _ (u t) := fun t => Units.ext (by
      rw [expG_val, ← diagonal_smul, exp_diagonal]
      ext i k; simp [uv, GeneralLinearGroup.scalar, diagonal_apply, Pi.exp_def])
    have cd : DifferentiableAt ℝ (fun t => c (u t)) 0 :=
      ((s.contDiffAt (isOpen_ne.mem_nhds (u 0).ne_zero)).differentiableAt (by simp)).comp 0
        (f := fun t : ℝ => NormedSpace.exp (t • z)) (hasDerivAt_exp_smul_const z 0).differentiableAt
    have fs : ∀ x t, f (x * matrixExpGL (diagonal fun _ : Fin n => z) t) = c (u t) * f x := fun x t => by
      rw [e, span_scalar (fun _ h => h) (a hf), e0]
    have d := (t1 f hf).2.2 (diagonal fun _ => z) g
    rw [show lieDerivativeAlong _ _ f = deriv (fun t => c (u t)) 0 • f from funext fun x => lD_eq_of_hasDerivAt (by
      simp only [fs]; exact cd.hasDerivAt.mul_const _), map_smul] at d
    simp only [e, hV _ (t1 f hf).1] at d
    have := hom_eq (h := fun t => om (u t)) (by simp [u1]) (by simp [u1]) (by simp [u0]) (by simp [u0])
      (by simpa [mul_assoc, show T f g ≠ 0 from hg] using d.mul_const (T f g)⁻¹) cd.hasDerivAt 1
    rwa [show u 1 = y from Units.ext (by simp [uv, hy])] at this
  · have k : GeneralLinearGroup.scalar (Fin n) (-1 : 𝕜ˣ) ∈ UnitaryMaximalCompact 𝕜 (Fin n) := mem_unitaryMaximalCompact.2 (by
      ext i k
      simp [GeneralLinearGroup.scalar, Matrix.mul_apply, diagonal_apply, Matrix.one_apply])
    have := congrFun ((t1 f hf).2.1 _ k) g
    rw [show rt (GeneralLinearGroup.scalar (Fin n) (-1 : 𝕜ˣ)) f = c (-1) • f from funext fun x => by
      have h1 := span_scalar (fun _ h => h) (a hf) (-1 : 𝕜ˣ) x
      rw [e0] at h1
      simpa [rt] using h1, map_smul] at this
    simp only [rt, hV _ (t1 f hf).1, Pi.smul_apply, smul_eq_mul] at this
    exact (mul_right_cancel₀ hg this).symm
end loc
end BaseChangeAndInduction.ThetaCharacterExistence
end
end
