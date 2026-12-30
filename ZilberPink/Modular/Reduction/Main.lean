import Mathlib
import ZilberPink.Modular.Statement
import ZilberPink.Modular.Reduction.Statement
import ZilberPink.ModularCurves.Defs
import ZilberPink.ModularCurves.JInvariant.ModularPolynomial
import ZilberPink.ModularCurves.JInvariant.Surjectivity
import ZilberPink.ModularCurves.JInvariant.Lemmas
import ZilberPink.ModularCurves.GeneralField.Algebraicity
import ZilberPink.Modular.AxSchanuel.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.Z.MainReduction₂

open ZilberPinkModularCurves (ModRel IsCMValue ComplexZeroSet)
open Classical

theorem modRel_one_self (z : ℂ) : ModRel 1 z z := by
  obtain ⟨τ, hτ⟩ := ZilberPinkModularCurves.J.J2_holds z
  exact ⟨τ, τ, by simp, hτ.symm, hτ.symm⟩

theorem liesInSpecialDimLe_card {n : ℕ} (Y : Set (Fin n → ℂ)) : ZilberPinkModular.LiesInSpecialDimLe Y n :=
  ⟨Finset.univ, by simp, fun i =>
    Or.inr ⟨i, Finset.mem_univ i, 1, fun x _ => modRel_one_self (x i)⟩⟩

theorem modRel_trans {N M : ℕ} {x y w : ℂ} (h1 : ModRel N x y) (h2 : ModRel M y w) :
    ∃ K : ℕ, ModRel K x w :=
  ZilberPinkModularCurves.J.modularRelTrans_holds N M x y w h1 h2

theorem cm_of_modRel {N : ℕ} {x y : ℂ} (h : ModRel N x y) (hx : IsCMValue x) : IsCMValue y :=
  (ZilberPinkModularCurves.J.modularRelPreservesCM_holds N x y h).1 hx

theorem cm_of_self {N : ℕ} {x : ℂ} (hN : 2 ≤ N) (h : ModRel N x x) : IsCMValue x :=
  (ZilberPinkModularCurves.J.isCMIffModularRelSelf_holds x).2 ⟨N, hN, h⟩

theorem mem_algebraicClosure_of_isCM {x : ℂ} (hx : IsCMValue x) : x ∈ algebraicClosure ℚ ℂ := by
  obtain ⟨N, hN, h⟩ := (ZilberPinkModularCurves.J.isCMIffModularRelSelf_holds x).1 hx
  exact ZilberPinkModularCurves.C.modularRelSelfAlgebraic_holds N hN x h

theorem countable_adjoin (s : Finset ℂ) :
    Countable (IntermediateField.adjoin ℚ (s : Set ℂ)) := by
  rw [← Cardinal.mk_le_aleph0_iff]
  refine (IntermediateField.cardinalMk_adjoin_le (F := ℚ) (s : Set ℂ)).trans ?_
  exact sup_le (sup_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl

theorem pointSpecialDimLe_iff {n : ℕ} (x : Fin n → ℂ) (r : ℕ) :
    PointSpecialDimLe x r ↔ ∃ T : Finset (Fin n), T.card ≤ r ∧
      ∀ i, IsCMValue (x i) ∨ ∃ a ∈ T, ∃ N : ℕ, ModRel N (x a) (x i) := by
  unfold PointSpecialDimLe ZilberPinkModular.LiesInSpecialDimLe
  constructor
  · rintro ⟨T, hT, h⟩
    refine ⟨T, hT, fun i => ?_⟩
    rcases h i with ⟨c, hc, hcx⟩ | ⟨a, ha, N, hN⟩
    · left
      rw [hcx x (Set.mem_singleton x)]
      exact hc
    · exact Or.inr ⟨a, ha, N, hN x (Set.mem_singleton x)⟩
  · rintro ⟨T, hT, h⟩
    refine ⟨T, hT, fun i => ?_⟩
    rcases h i with hc | ⟨a, ha, N, hN⟩
    · exact Or.inl ⟨x i, hc, fun y hy => by rw [Set.mem_singleton_iff.mp hy]⟩
    · exact Or.inr ⟨a, ha, N, fun y hy => by rw [Set.mem_singleton_iff.mp hy]; exact hN⟩

theorem o1a {n : ℕ} (hT5a : T5a) (hT5b : T5b) (p : Ideal (MvPolynomial (Fin n) ℂ))
    (hp : p.IsPrime) (T' : Finset (Fin n)) (hT' : IsMinimalSpecialCoordinateSet p T') :
    ∀ i ∈ T', ∀ k ∈ T', ∀ N : ℕ, ¬ ∀ y ∈ ComplexZeroSet p, ZilberPinkModularCurves.Rel N y i k := by
  intro i hi k hk N hall
  obtain ⟨x, hxV, -, hxg⟩ := hT5a n p hp _ (countable_adjoin ∅)
  have hsp := (hT5b n p hp x hxV hxg).2
  have hrel := hall x hxV
  have hle : PointSpecialDimLe x (T'.card - 1) := by
    rw [pointSpecialDimLe_iff]
    by_cases hik : i = k
    · rw [← hik] at hrel
      have hcm : IsCMValue (x i) := cm_of_self (hrel.2 rfl) hrel.1
      refine ⟨T'.erase i, by rw [Finset.card_erase_of_mem hi], fun j => ?_⟩
      rcases hT'.1 j with ⟨c, hc, hcx⟩ | ⟨a, ha, M, haM⟩
      · left
        rw [hcx x hxV]
        exact hc
      · by_cases hai : a = i
        · rw [hai] at haM
          exact Or.inl (cm_of_modRel (haM x hxV) hcm)
        · exact Or.inr ⟨a, Finset.mem_erase.mpr ⟨hai, ha⟩, M, haM x hxV⟩
    · refine ⟨T'.erase k, by rw [Finset.card_erase_of_mem hk], fun j => ?_⟩
      rcases hT'.1 j with ⟨c, hc, hcx⟩ | ⟨a, ha, M, haM⟩
      · left
        rw [hcx x hxV]
        exact hc
      · by_cases hak : a = k
        · rw [hak] at haM
          obtain ⟨K, hK⟩ := modRel_trans hrel.1 (haM x hxV)
          exact Or.inr ⟨i, Finset.mem_erase.mpr ⟨hik, hi⟩, K, hK⟩
        · exact Or.inr ⟨a, Finset.mem_erase.mpr ⟨hak, ha⟩, M, haM x hxV⟩
  have h1 : ZilberPinkModular.LiesInSpecialDimLe (ComplexZeroSet p) (T'.card - 1) := (hsp _).mpr hle
  have h2 := Nat.sInf_le (show T'.card - 1 ∈ {r : ℕ | ZilberPinkModular.LiesInSpecialDimLe (ComplexZeroSet p) r} from h1)
  rw [← hT'.2] at h2
  have h3 : 0 < T'.card := Finset.card_pos.mpr ⟨i, hi⟩
  omega

noncomputable def restr {n : ℕ} (T' : Finset (Fin n)) (u : Fin n → ℂ) : Fin T'.card → ℂ :=
  fun a => u (T'.equivFin.symm a)

theorem restr_equivFin {n : ℕ} (T' : Finset (Fin n)) (u : Fin n → ℂ) (t : Fin n) (ht : t ∈ T') :
    restr T' u (T'.equivFin ⟨t, ht⟩) = u t := by
  simp [restr]

noncomputable def coordinateImageInSubset {n : ℕ} (T' : Finset (Fin n)) (u : Fin n → ℂ) (t : Fin n) :
    Finset (Fin T'.card) :=
  if h : t ∈ T' then {T'.equivFin ⟨t, h⟩}
  else if h2 : ∃ b, b ∈ T' ∧ ∃ M : ℕ, ModRel M (u b) (u t) then
    {T'.equivFin ⟨h2.choose, h2.choose_spec.1⟩}
  else ∅

theorem card_coordinateImageInSubset_le_one {n : ℕ} (T' : Finset (Fin n)) (u : Fin n → ℂ) (t : Fin n) :
    (coordinateImageInSubset T' u t).card ≤ 1 := by
  unfold coordinateImageInSubset
  split_ifs <;> simp

theorem pointSpecialDimLe_restr {n : ℕ} {p : Ideal (MvPolynomial (Fin n) ℂ)} {T' : Finset (Fin n)}
    (hT : SpT (ComplexZeroSet p) T') {u : Fin n → ℂ} (hu : u ∈ ComplexZeroSet p) {r : ℕ} (hr : PointSpecialDimLe u r) :
    PointSpecialDimLe (restr T' u) r := by
  rw [pointSpecialDimLe_iff] at hr ⊢
  obtain ⟨Tm, hTm, hsp⟩ := hr
  refine ⟨Tm.biUnion (coordinateImageInSubset T' u), ?_, fun j => ?_⟩
  · refine le_trans Finset.card_biUnion_le (le_trans ?_ hTm)
    calc ∑ t ∈ Tm, (coordinateImageInSubset T' u t).card ≤ ∑ _t ∈ Tm, 1 :=
          Finset.sum_le_sum fun t _ => card_coordinateImageInSubset_le_one T' u t
      _ = Tm.card := by simp
  · rcases hsp (T'.equivFin.symm j) with hcm | ⟨t, ht, N, hN⟩
    · exact Or.inl hcm
    · by_cases htT : t ∈ T'
      · refine Or.inr ⟨T'.equivFin ⟨t, htT⟩, Finset.mem_biUnion.mpr ⟨t, ht, ?_⟩, N, ?_⟩
        · unfold coordinateImageInSubset
          rw [dif_pos htT]
          exact Finset.mem_singleton_self _
        · rw [restr_equivFin]
          exact hN
      · by_cases h2 : ∃ b, b ∈ T' ∧ ∃ M : ℕ, ModRel M (u b) (u t)
        · obtain ⟨K, hK⟩ := modRel_trans h2.choose_spec.2.choose_spec hN
          refine Or.inr ⟨T'.equivFin ⟨h2.choose, h2.choose_spec.1⟩,
            Finset.mem_biUnion.mpr ⟨t, ht, ?_⟩, K, ?_⟩
          · unfold coordinateImageInSubset
            rw [dif_neg htT, dif_pos h2]
            exact Finset.mem_singleton_self _
          · rw [restr_equivFin]
            exact hK
        · rcases hT t with ⟨c, hc, hcx⟩ | ⟨a, ha, M, haM⟩
          · rw [hcx u hu] at hN
            exact Or.inl (cm_of_modRel hN hc)
          · exact absurd ⟨a, ha, M, haM u hu⟩ h2

theorem isAlg_of_sub {K1 K2 : Type} [Field K1] [Field K2] [Algebra K1 ℂ] [Algebra K2 ℂ]
    (S1 : IntermediateField K1 ℂ) (S2 : IntermediateField K2 ℂ) (h : ∀ z ∈ S1, z ∈ S2) {y : ℂ}
    (hy : IsAlgebraic S1 y) : IsAlgebraic S2 y := by
  let i : S1 →+* S2 :=
    { toFun := fun a => ⟨a.1, h a.1 a.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  obtain ⟨P, hP, hPy⟩ := hy
  refine ⟨P.map i, (Polynomial.map_ne_zero_iff i.injective).mpr hP, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at hPy
  have hc : (algebraMap S2 ℂ).comp i = algebraMap S1 ℂ := RingHom.ext fun _ => rfl
  rw [hc]
  exact hPy

theorem alg_restr {n : ℕ} (hT6 : T6) {p : Ideal (MvPolynomial (Fin n) ℂ)} {T' : Finset (Fin n)}
    (hT : SpT (ComplexZeroSet p) T') {u : Fin n → ℂ} (hu : u ∈ ComplexZeroSet p) (K0 : IntermediateField ℚ ℂ) :
    ∀ z ∈ Set.range u, IsAlgebraic (IntermediateField.adjoin K0 (Set.range (restr T' u))) z := by
  set E := IntermediateField.adjoin K0 (Set.range (restr T' u)) with hE
  let Eb : IntermediateField E ℂ := algebraicClosure E ℂ
  have hmemE : ∀ z ∈ E, z ∈ Eb := fun z hz => by
    have h1 : IsAlgebraic E (algebraMap E ℂ ⟨z, hz⟩) := isAlgebraic_algebraMap _
    exact (mem_algebraicClosure_iff (F := E) (E := ℂ)).mpr h1
  have hqb : ∀ z ∈ algebraicClosure ℚ ℂ, z ∈ Eb := fun z hz => by
    have h1 : IsAlgebraic ℚ z := (mem_algebraicClosure_iff (F := ℚ) (E := ℂ)).mp hz
    exact (mem_algebraicClosure_iff (F := E) (E := ℂ)).mpr (h1.tower_top E)
  have hEb : ∀ y : ℂ, IsAlgebraic Eb y → IsAlgebraic E y := fun y hy => hy.restrictScalars (R := E)
  let EbQ : IntermediateField ZilberPinkModularCurves.Qb ℂ :=
    { carrier := (Eb : Set ℂ)
      mul_mem' := fun ha hb => Eb.mul_mem ha hb
      one_mem' := Eb.one_mem
      add_mem' := fun ha hb => Eb.add_mem ha hb
      zero_mem' := Eb.zero_mem
      algebraMap_mem' := fun z => hqb z z.2
      inv_mem' := fun x hx => Eb.inv_mem hx }
  rintro _ ⟨j, rfl⟩
  by_cases hj : j ∈ T'
  · have h1 : u j ∈ E := by
      apply IntermediateField.subset_adjoin
      exact ⟨T'.equivFin ⟨j, hj⟩, restr_equivFin T' u j hj⟩
    exact (mem_algebraicClosure_iff (F := E) (E := ℂ)).mp (hmemE _ h1)
  · rcases hT j with ⟨c, hc, hcx⟩ | ⟨a, ha, M, haM⟩
    · rw [← hcx u hu] at hc
      exact (mem_algebraicClosure_iff (F := E) (E := ℂ)).mp (hqb _ (mem_algebraicClosure_of_isCM hc))
    · have h1 := hT6 M (u a) (u j) (haM u hu)
      have hua : u a ∈ Eb := hmemE _ (IntermediateField.subset_adjoin _ _
        ⟨T'.equivFin ⟨a, ha⟩, restr_equivFin T' u a ha⟩)
      have hle : IntermediateField.adjoin ZilberPinkModularCurves.Qb {u a} ≤ EbQ :=
        IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hua)
      exact hEb _ (isAlg_of_sub _ Eb (fun z hz => hle hz) h1)

theorem rk_restr {n : ℕ} (hR1b : ZilberPinkModular.S.R1b) (hT6 : T6) {p : Ideal (MvPolynomial (Fin n) ℂ)}
    {T' : Finset (Fin n)} (hT : SpT (ComplexZeroSet p) T') {u : Fin n → ℂ} (hu : u ∈ ComplexZeroSet p)
    (K0 : IntermediateField ℚ ℂ) :
    ZilberPinkModular.rk K0 (Set.range u) ≤ ZilberPinkModular.rk K0 (Set.range (restr T' u)) := by
  have h := hR1b K0 ℂ (Set.range u) (Set.range (restr T' u)) (alg_restr hT6 hT hu K0)
  rw [← h]
  exact Matroid.eRk_mono _ Set.subset_union_left

theorem exists_dep {n : ℕ} (p : Ideal (MvPolynomial (Fin n) ℂ)) {m : ℕ} (e : Fin m → Fin n)
    (S : Finset (Fin m)) (hS : S.card = ZilberPinkModular.transcendenceDimension p + 1) :
    ∃ G : MvPolynomial S ℂ, G ≠ 0 ∧ MvPolynomial.rename (fun a : S => e a) G ∈ p := by
  by_contra hcon
  have hcon' : ∀ G : MvPolynomial S ℂ, G ≠ 0 → MvPolynomial.rename (fun a : S => e a) G ∉ p :=
    fun G hG hmem => hcon ⟨G, hG, hmem⟩
  have key : ∀ G : MvPolynomial S ℂ,
      MvPolynomial.aeval (fun a : S => Ideal.Quotient.mkₐ ℂ p (MvPolynomial.X (e a))) G =
        Ideal.Quotient.mkₐ ℂ p (MvPolynomial.rename (fun a : S => e a) G) := by
    intro G
    calc MvPolynomial.aeval (fun a : S => Ideal.Quotient.mkₐ ℂ p (MvPolynomial.X (e a))) G
        = MvPolynomial.aeval ((fun i => Ideal.Quotient.mkₐ ℂ p (MvPolynomial.X i)) ∘
            fun a : S => e a) G := rfl
      _ = MvPolynomial.aeval (fun i => Ideal.Quotient.mkₐ ℂ p (MvPolynomial.X i))
            (MvPolynomial.rename (fun a : S => e a) G) := (MvPolynomial.aeval_rename _ _ _).symm
      _ = Ideal.Quotient.mkₐ ℂ p (MvPolynomial.rename (fun a : S => e a) G) := by
          rw [← MvPolynomial.comp_aeval, AlgHom.comp_apply, MvPolynomial.aeval_X_left_apply]
  have hind : AlgebraicIndependent ℂ
      (fun a : S => Ideal.Quotient.mkₐ ℂ p (MvPolynomial.X (e a))) := by
    rw [algebraicIndependent_iff]
    intro G hG
    by_contra hne
    apply hcon' G hne
    rw [key, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at hG
    exact hG
  have h1 := hind.cardinalMk_le_trdeg
  have htr : Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ ⧸ p) ≤ n := by
    have h3 : Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ ⧸ p) ≤
        Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ) :=
      trdeg_le_of_surjective (Ideal.Quotient.mkₐ ℂ p) Ideal.Quotient.mk_surjective
    have h4 : Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ) = n := by
      rw [MvPolynomial.trdeg_of_isDomain]
      simp
    rwa [h4] at h3
  rw [Cardinal.mk_coe_finset] at h1
  have h5 := Cardinal.toNat_le_toNat h1 (lt_of_le_of_lt htr Cardinal.natCast_lt_aleph0)
  rw [Cardinal.toNat_natCast] at h5
  unfold ZilberPinkModular.transcendenceDimension at hS
  omega

theorem vc_mono {n : ℕ} {p q : Ideal (MvPolynomial (Fin n) ℂ)} (h : p ≤ q) {y : Fin n → ℂ}
    (hy : y ∈ ComplexZeroSet q) : y ∈ ComplexZeroSet p := fun F hF => hy F (h hF)

theorem exists_isMinimalSpecialCoordinateSet {n : ℕ} (p : Ideal (MvPolynomial (Fin n) ℂ)) : ∃ T', IsMinimalSpecialCoordinateSet p T' := by
  have hne : {r : ℕ | ZilberPinkModular.LiesInSpecialDimLe (ComplexZeroSet p) r}.Nonempty := ⟨n, liesInSpecialDimLe_card _⟩
  obtain ⟨T, hT, hsp⟩ := Nat.sInf_mem hne
  exact ⟨T, hsp, le_antisymm hT (Nat.sInf_le ⟨T, le_rfl, hsp⟩)⟩

noncomputable def mx {n : ℕ} (x : Fin n → ℂ) : Ideal (MvPolynomial (Fin n) ℂ) :=
  RingHom.ker (MvPolynomial.eval x)

end ZilberPinkModular.Z.MainReduction₂
