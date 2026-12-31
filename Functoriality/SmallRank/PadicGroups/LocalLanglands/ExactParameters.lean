import Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Functoriality.SmallRank.AutomorphicForms.TensorProducts.JordanChains
import Functoriality.SmallRank.GaloisRepresentations.Basics.WeilDelignePurity
import Functoriality.SmallRank.AutomorphicForms.CMFields.GlobalInduction
import Functoriality.SmallRank.ClassFieldTheory.ArtinMap.TraceNormFormulas
import Functoriality.SmallRank.PadicGroups.TransportOfStructure.WhittakerModels
import Functoriality.SmallRank.AutomorphicForms.LocalComponents.GaloisConjugates
section
open NumberField Filter
open scoped Classical Pointwise
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
def SmP {x : Pt} (φ : Par x) : Prop := ∀ a ∈ φ, |a.2| < 1 / 2
def ExP : Prop := ∀ (x : Pt) (φ φ' : Par x), SmP φ → SmP φ' → sup φ = sup φ' → φ = φ'
def UnitaryCuspidalParameters : Prop := SupercuspidalCorrespondenceExists → ∀ (k : Fld) [NumberField k] (π : CF k) (v : AutomorphicTensorProduct.Pl k), π.f.Unitary → SmP (π.f.par (ptV k v)) ∧
  (TensorProductLocalParameters.TpF π v ↔ ∀ a ∈ π.f.par (ptV k v), a.2 = 0) ∧
  ((∀ c ∈ supp (localComponentClass π.f v), Ex c 0) ↔ ∀ a ∈ sup (π.f.par (ptV k v)), a.2 = 0) ∧
  ((π.f.loc v).Sph → (TensorProductLocalParameters.TpS π v ↔ ∀ a ∈ π.f.par (ptV k v), a.2 = 0))
def ParameterRestrictionInduction : Prop := ∀ (x y : Pt) (s : G), x.k ≤ y.k → s ∈ Gal x.k → y.P = s • x.P →
  (∀ φ, chP y (resP x y s φ) = restrictConjCharacter y.W s (chP x φ) ∧ (SmP φ → SmP (resP x y s φ))) ∧
  ∀ φ, chP x (indP x y s φ) = restrictConjCharacter x.W s⁻¹ (induceCharacter (WW x.k y.P) y.W (chP y φ)) ∧ (SmP φ → SmP (indP x y s φ))
section
variable {k k' : Fld} [NumberField k] [NumberField k']
abbrev isobaricParamAtPlace (A : Isob k) (v : AutomorphicTensorProduct.Pl k) : Par (ptV k v) := parI (ptV k v) A
def IsResF (h : k ≤ k') (A : Isob k) (A' : Isob k') : Prop := ∀ v w, PlaceLiesOver₆ h v w →
  isobaricParamAtPlace A' w = resP (ptV k v) (ptV k' w) (mv (ptV k v) (ptV k' w)) (isobaricParamAtPlace A v)
def IsIndF (h : k ≤ k') (B : Isob k') (A : Isob k) : Prop := ∀ v, isobaricParamAtPlace A v = indFin h (isobaricParamAtPlace B) v
end
def T3x : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ (X Z B : Isob k) (v : AutomorphicTensorProduct.Pl k), AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → AutomorphicTensorProduct.Unit B → IsWeakTensorProduct₂ X Z B →
  (∀ a ∈ isobaricParamAtPlace X v, a.2 = 0) → isobaricParamAtPlace B v = tenP (isobaricParamAtPlace X v) (isobaricParamAtPlace Z v)
def BcG : Prop := TensorProductLocalParameters.CMInductionBaseChangeExist → TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ (K : Fld) [NumberField K] [IsCMField K] (h : k ≤ K), IsUnramifiedCMField K →
  ∀ (A : Isob k) (A' : Isob K), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → (WBC h A A' → IsResF h A A') ∧ (IsWeakAutomorphicInduction h A' A → IsIndF h A' A)
def VirtualInductionSum : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ (A : Isob k) (F F' : Multiset (UnitaryHeckeCharacterOver k)), Real A (fun P => RR F P - RR F' P) →
  ∀ P hP, wI (PolarisedDeformation.pt k P hP) A + RR F' P = RR F P
def ArtinFinitePlaces : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ (N : ℕ) (ρ : Gal k →* Mat N ℂ) (A : Isob k), Continuous ρ →
  Real A (fun P => restrictConjCharacter (WW k P) 1 (WeilDeligneTheory.ch ρ)) → ∀ v, ∃ V : WeilDeligneRep₂ k (ptV k v).P ℂ N, V.N = 0 ∧
    (∀ w (g : Gal k), (g : G) = w.1 → V.ρ w = ρ g) ∧ isobaricParamAtPlace A v = V.par
def ExX : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] (h : k ≤ k') (A : Isob k) (A' : Isob k') v w, AutomorphicTensorProduct.Unit A →
  AutomorphicTensorProduct.Unit A' → IsExactAtSplitPlaces h A A' → PlaceLiesOver₆ h v w → (∃ e, IsSplitCompletionIso (incl h) v w e) →
  isobaricParamAtPlace A' w = resP (ptV k v) (ptV k' w) (mv (ptV k v) (ptV k' w)) (isobaricParamAtPlace A v)
end LocalLanglandsCorrespondence
end
end
section
open NumberField Filter
open scoped Classical Pointwise
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc
namespace exp
variable {x : Pt}
theorem mem_sup {φ : Par x} {c : (locOf x).Irr × ℝ} : c ∈ sup φ ↔
    ∃ a ∈ φ, ∃ j : ℕ, j ≤ a.1.2 ∧ c = ((a.1.1, 0), a.2 + ((a.1.2 : ℝ) / 2 - j)) := by
  simp only [sup, Multiset.mem_bind, Multiset.mem_map, Multiset.mem_range]
  constructor
  · rintro ⟨a, ha, j, hj, rfl⟩
    refine ⟨a, ha, j, Nat.lt_succ_iff.1 hj, ?_⟩
    show ((a.1.1, 0), a.2 + ((((a.1.2 + 1 : ℕ) : ℝ) - 1) / 2 - j)) = _
    push_cast; ring_nf
  · rintro ⟨a, ha, j, hj, rfl⟩
    refine ⟨a, ha, j, Nat.lt_succ_iff.2 hj, ?_⟩
    show ((a.1.1, 0), a.2 + ((((a.1.2 + 1 : ℕ) : ℝ) - 1) / 2 - j)) = _
    push_cast; ring_nf
theorem sup_cons (p : (locOf x).Irr × ℝ) (φ : Par x) : sup (p ::ₘ φ) = sup {p} + sup φ := by
  simp [sup, Multiset.cons_bind]
theorem key {φ' : Par x} (h : SmP φ') {p : (locOf x).Irr × ℝ} (hm : ∀ q ∈ φ', q.1.2 ≤ p.1.2)
    (hs : ∀ c ∈ sup ({p} : Par x), c ∈ sup φ') : p ∈ φ' := by
  obtain ⟨⟨a, n⟩, t⟩ := p
  have top := hs _ (mem_sup.2 ⟨_, Multiset.mem_singleton_self _, 0, Nat.zero_le _, rfl⟩)
  have bot := hs _ (mem_sup.2 ⟨_, Multiset.mem_singleton_self _, n, le_rfl, rfl⟩)
  obtain ⟨⟨⟨b, m⟩, r⟩, hq, i, hi, e⟩ := mem_sup.1 top
  obtain ⟨⟨⟨b', m'⟩, r'⟩, hq', i', hi', e'⟩ := mem_sup.1 bot
  have g : b = a := congrArg (fun c : (locOf x).Irr × ℝ => (c.1 : IrrF x).1) e.symm
  have g' : b' = a := congrArg (fun c : (locOf x).Irr × ℝ => (c.1 : IrrF x).1) e'.symm
  subst g
  subst g'
  replace e := congrArg Prod.snd e
  replace e' := congrArg Prod.snd e'
  simp only at e e'
  have l := abs_lt.1 (h _ hq)
  have l' := abs_lt.1 (h _ hq')
  have mm := hm _ hq
  have mm' := hm _ hq'
  simp only at l l' mm mm' hi hi'
  have D : (((2 * n - m + m' + 2 * i - 2 * i' : ℤ)) : ℝ) = 2 * (r - r') := by
    push_cast; push_cast at e e'; linarith
  have D1 : (2 * n - m + m' + 2 * i - 2 * i' : ℤ) < 2 := by
    have : (((2 * n - m + m' + 2 * i - 2 * i' : ℤ)) : ℝ) < ((2 : ℤ) : ℝ) := by rw [D]; push_cast; linarith
    exact_mod_cast this
  have c : (i = 0 ∧ m = n) ∨ (i' = n ∧ m' = n) := by omega
  rcases c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have : r = t := by push_cast at e; linarith
    exact this ▸ hq
  · have : r' = t := by linarith
    exact this ▸ hq'
theorem aux : ∀ (N : ℕ) (φ φ' : Par x), φ.card = N → SmP φ → SmP φ' → sup φ = sup φ' → φ = φ' := by
  intro N
  induction N with
  | zero =>
    intro φ φ' c _ _ e
    obtain rfl := Multiset.card_eq_zero.1 c
    refine (Multiset.eq_zero_of_forall_notMem fun a ha => ?_).symm
    have : _ ∈ sup φ' := mem_sup.2 ⟨a, ha, 0, Nat.zero_le _, rfl⟩
    rw [← e] at this
    simp [sup] at this
    exact (Multiset.notMem_zero _ this)
  | succ N ih =>
    intro φ φ' c s s' e
    have ne : φ + φ' ≠ 0 := fun z => by
      have := congrArg Multiset.card z
      simp [c] at this
    obtain ⟨p, hp, hm⟩ := Multiset.exists_max_image (fun a : (locOf x).Irr × ℝ => (a.1 : IrrF x).2) ne
    have sub : ∀ {ψ : Par x}, p ∈ ψ → ∀ c ∈ sup ({p} : Par x), c ∈ sup ψ := fun {ψ} m c hc => by
      obtain ⟨ψ', rfl⟩ := Multiset.exists_cons_of_mem m
      rw [sup_cons]; exact Multiset.mem_add.2 (Or.inl hc)
    have h1 : p ∈ φ ∧ p ∈ φ' := by
      rcases Multiset.mem_add.1 hp with m | m
      · exact ⟨m, key s' (fun q hq => hm q (Multiset.mem_add.2 (Or.inr hq))) (e ▸ sub m)⟩
      · exact ⟨key s (fun q hq => hm q (Multiset.mem_add.2 (Or.inl hq))) (e ▸ sub m), m⟩
    obtain ⟨ψ, rfl⟩ := Multiset.exists_cons_of_mem h1.1
    obtain ⟨ψ', rfl⟩ := Multiset.exists_cons_of_mem h1.2
    rw [sup_cons, sup_cons] at e
    rw [ih ψ ψ' (by simpa using c) (fun a m => s a (Multiset.mem_cons_of_mem m))
      (fun a m => s' a (Multiset.mem_cons_of_mem m)) (add_left_cancel e)]
end exp
theorem exP : ExP := fun _ φ φ' s s' e => exp.aux _ φ φ' rfl s s' e
end LocalLanglandsCorrespondence
end
end
section
open NumberField Filter
open scoped Classical Pointwise
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc
namespace ParameterRestrictionInduction₂
variable {x y : Pt} {s : G}
theorem tau_eq_tau_conj_of_over (o : WeilDeligneTheory.Ov x y s) {g : G} (hg : g ∈ y.W) : WeilDeligneTheory.tau weil y g = WeilDeligneTheory.tau weil x (s⁻¹ * g * s) :=
  Units.ext (by simpa [WeilDeligneTheory.tau] using o.nrm weil (1 / 2) hg)
theorem paramChar_restrict_of_over (o : WeilDeligneTheory.Ov x y s) (φ : Par x) : chP y (resP x y s φ) = restrictConjCharacter y.W s (chP x φ) := funext fun g => by
  by_cases hg : g ∈ y.W
  · rw [parameterCharacter_eq_invariant weil y]
    refine (Z_res weil o φ _ g).trans ?_
    rw [restrictConjCharacter_of_mem hg, restrictConjCharacter_of_mem hg, parameterCharacter_eq_invariant weil x, tau_eq_tau_conj_of_over o hg]
  · rw [parameterCharacter_eq_invariant weil y]
    exact (Z_not y _ _ hg).trans (restrictConjCharacter_of_not_mem hg).symm
theorem paramChar_induced (o : WeilDeligneTheory.Ov x y s) (φ : Par y) :
    chP x (indP x y s φ) = restrictConjCharacter x.W s⁻¹ (induceCharacter (WW x.k y.P) y.W (chP y φ)) := funext fun g => by
  obtain ⟨T, _, r, hr⟩ := o.reps weil
  have hb := isWeilCharacter_iff.1 (recs.isWeilChar_paramChar φ)
  rw [parameterCharacter_eq_invariant weil x, o.ind_eq weil hr hb]
  refine (Z_ind weil o hr φ _ g).trans (Finset.sum_congr rfl fun τ _ => ?_)
  by_cases e : (s⁻¹ * r τ)⁻¹ * g * (s⁻¹ * r τ) ∈ y.W
  · have a := o.nrm weil (1 / 2) e
    have m : s⁻¹ * r τ * s ∈ x.W := (o.memW weil).1 (hr.mem τ)
    have c := nrm_conj weil (x := x) (1 / 2 : ℂ) ((weil.le x).2 m) g
    have e2 : WeilDeligneTheory.tau weil x g = WeilDeligneTheory.tau weil y ((s⁻¹ * r τ)⁻¹ * g * (s⁻¹ * r τ)) := Units.ext (by
      simp only [WeilDeligneTheory.tau, Units.val_mk0, a, ← c]
      simp only [mul_inv_rev, inv_inv, mul_assoc])
    rw [parameterCharacter_eq_invariant weil y, e2]
  · rw [parameterCharacter_eq_invariant weil y]
    exact (Z_not y φ _ e).trans (Z_not y φ _ e).symm
theorem smooth_parameter_restrict {φ : Par x} (h : SmP φ) : SmP (resP x y s φ) := fun a ha => by
  obtain ⟨b, hb, hc⟩ := Multiset.mem_bind.1 ha
  obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hc
  exact h b hb
theorem smooth_parameter_induce {φ : Par y} (h : SmP φ) : SmP (indP x y s φ) := fun a ha => by
  obtain ⟨b, hb, hc⟩ := Multiset.mem_bind.1 ha
  obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hc
  exact h b hb
end ParameterRestrictionInduction₂
theorem parameterRestrictionInduction_holds : ParameterRestrictionInduction := fun _ _ _ l m e =>
  have o : WeilDeligneTheory.Ov _ _ _ := ⟨l, m, e⟩
  ⟨fun _ => ⟨ParameterRestrictionInduction₂.paramChar_restrict_of_over o _, ParameterRestrictionInduction₂.smooth_parameter_restrict⟩, fun _ => ⟨ParameterRestrictionInduction₂.paramChar_induced o _, ParameterRestrictionInduction₂.smooth_parameter_induce⟩⟩
end LocalLanglandsCorrespondence
end
end
section
open NumberField Filter
open scoped Classical Pointwise
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc
namespace ParameterRestrictionInduction₂
theorem smooth_parI (U : UnitaryCuspidalParameters) (S : SupercuspidalCorrespondenceExists) {k : Fld} [NumberField k] {A : Isob k} (u : AutomorphicTensorProduct.Unit A) (v : AutomorphicTensorProduct.Pl k) :
    SmP (isobaricParamAtPlace A v) := fun a ha => by
  obtain ⟨π, hπ, h⟩ := Multiset.mem_bind.1 ha
  exact (U S k π v (u π hπ)).1 a h
theorem par_eq (E : ExP) {x : Pt} {φ φ' : Par x} (h : SmP φ) (h' : SmP φ') (e : chP x φ = chP x φ') : φ = φ' :=
  E x φ φ' h h' ((recs.paramChar_eq_iff_support_eq φ φ').1 e)
theorem smP_tenP {x : Pt} {φ φ' : Par x} (h0 : ∀ a ∈ φ, a.2 = 0) (h : SmP φ') : SmP (tenP φ φ') := fun a ha => by
  obtain ⟨b, hb, h1⟩ := Multiset.mem_bind.1 ha
  obtain ⟨c, hc, h2⟩ := Multiset.mem_bind.1 h1
  obtain ⟨d, -, rfl⟩ := Multiset.mem_map.1 h2
  simpa [h0 b hb] using h c hc
theorem isobaricChar_smul_prime (S : SupercuspidalCorrespondenceExists) (T : ReciprocityTransport) (x : Pt) {s : G} {P' : Ideal Zb} (e : P' = s • x.P) (hP : P'.IsMaximal) (ho)
    (hs : s ∈ Gal x.k) (A : Isob x.k) :
    wI ⟨x.k, x.fd, x.v, P', hP, ho⟩ A = restrictConjCharacter (WW x.k P') s (wI x A) := by
  subst e; exact (T S).2 x s hP ho A hs
theorem wI_mid_eq_resC (S : SupercuspidalCorrespondenceExists) (T : ReciprocityTransport) {x y : Pt} {s : G} (o : WeilDeligneTheory.Ov x y s) (A : Isob x.k) :
    wI o.mid A = restrictConjCharacter (WW x.k y.P) s (wI x A) :=
  isobaricChar_smul_prime S T x o.eq y.max _ o.mem A
theorem pt_eq (x : Pt) : PolarisedDeformation.pt x.k x.P x.max = x := by
  obtain ⟨k, fd, v, P, m, ov⟩ := x
  have e : (WeilDeligneTheory.ptP k fd P m).v = v := IsDedekindDomain.HeightOneSpectrum.ext ov
  show Pt.mk k fd (WeilDeligneTheory.ptP k fd P m).v P m _ = _
  congr
theorem d_eq {x y : Pt} (l : x.IsLocalExtension y) {e : x.K ≃+* y.K} (he : WeilDeligneTheory.F.Ex (WeilDeligneTheory.F.inc l.1) e.toRingHom) : x.D = y.D := by
  have d := WeilDeligneTheory.locDeg l ((WeilDeligneTheory.F.isExt_iff l.1).2 he)
  have f : (letI := e.toRingHom.toAlgebra; Module.finrank x.K y.K) = 1 := by
    let _ := e.toRingHom.toAlgebra
    have b : Function.Bijective (algebraMap x.K y.K) := e.bijective
    rw [← (AlgEquiv.ofBijective (Algebra.ofId x.K y.K) b).toLinearEquiv.finrank_eq, Module.finrank_self]
  rw [f] at d
  exact le_antisymm (Subgroup.relIndex_eq_one.1 d.symm) ((WeilDeligneTheory.F.ab_D l).le.trans inf_le_left)
theorem w_eq {x y : Pt} (l : x.IsLocalExtension y) (hD : x.D = y.D) : x.W = y.W := by
  rw [(weil.sub x y l).1]
  exact (inf_eq_left.2 fun g hg => by
    have : g ∈ y.D := hD ▸ (weil.le x).2 hg
    exact this.2).symm
end ParameterRestrictionInduction₂
open ParameterRestrictionInduction₂ in
theorem t3x (S : SupercuspidalCorrespondenceExists) (T : T3) (E : ExP) (U : UnitaryCuspidalParameters) : T3x := fun k _ _ hb X Z B v uX uZ uB W h0 =>
  E _ _ _ (smooth_parI U S uB v) (smP_tenP h0 (smooth_parI U S uZ v)) (@T (ptV k v) ‹IsCMField k› X Z B hb uX uZ W).2
namespace ParameterRestrictionInduction₂
variable {k k' : Fld} [NumberField k] [NumberField k'] {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {s : G}
theorem d_mid (o : WeilDeligneTheory.Ov (ptV k v) (ptV k' w) s) {e : (ptV k v).K ≃+* (ptV k' w).K} (he : BaseChangeAndInduction.IsSplitCompletionIso (incl h) v w e) :
    o.mid.D = (ptV k' w).D := d_eq o.mid_le (e := e) he
theorem isobaricChar_mid_eq_paramChar_restrict (S : SupercuspidalCorrespondenceExists) (T : ReciprocityTransport) {x y : Pt} (o : WeilDeligneTheory.Ov x y s) (hD : o.mid.D = y.D) (A : Isob x.k) :
    wI o.mid A = chP y (resP x y s (parI x A)) := by
  have hW : WW x.k y.P = y.W := w_eq (x := o.mid) (y := y) o.mid_le hD
  refine (wI_mid_eq_resC S T o A).trans ?_
  rw [paramChar_restrict_of_over o]
  exact congrArg (fun H => restrictConjCharacter H _ _) hW
end ParameterRestrictionInduction₂
open ParameterRestrictionInduction₂ in
theorem exX (S : SupercuspidalCorrespondenceExists) (eT : ExT) (T : ReciprocityTransport) (E : ExP) (U : UnitaryCuspidalParameters) : ExX := by
  intro k k' _ _ h A A' v w uA uA' B ow he
  obtain ⟨e, he⟩ := he
  have o := AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver ow
  have hD := d_mid o he
  have h1 : wI (ptV k' w) A' = wI o.mid A := eT o.mid _ o.mid_le A A' hD B
  exact par_eq E (smooth_parI U S uA' w) (smooth_parameter_restrict (smooth_parI U S uA v)) (h1.trans (isobaricChar_mid_eq_paramChar_restrict S T o hD A))
end LocalLanglandsCorrespondence
end
end
section
open NumberField Filter
open scoped Classical Pointwise
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc
namespace ParameterRestrictionInduction₂
variable {x y y' : Pt} {a b c s s' : G}
theorem paramChar_eq_zero_of_not_mem (φ : Par x) {g : G} (h : g ∉ x.W) : chP x φ g = 0 := by
  rw [parameterCharacter_eq_invariant weil x]; exact Z_not x φ _ h
theorem paramChar_conj (φ : Par x) {d : G} (hd : d ∈ x.D) (g : G) : chP x φ (d⁻¹ * g * d) = chP x φ g := by
  have e : WeilDeligneTheory.tau weil x (d⁻¹ * g * d) = WeilDeligneTheory.tau weil x g := Units.ext (by
    simp only [WeilDeligneTheory.tau, Units.val_mk0]; exact nrm_conj weil _ hd g)
  rw [parameterCharacter_eq_invariant weil x, parameterCharacter_eq_invariant weil x, e]
  exact Z_cls weil φ _ hd g
theorem res_all (e : y'.P = c • y.P) (h : AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr c y.k y'.k) (φ : Par y) (u : G) :
    restrictConjCharacter y'.W c (chP y φ) u = chP y φ (c⁻¹ * u * c) := by
  by_cases hu : u ∈ y'.W
  · exact restrictConjCharacter_of_mem hu
  · rw [restrictConjCharacter_of_not_mem hu, paramChar_eq_zero_of_not_mem φ fun m => hu ((AutomorphicRepresentationsGL.GaloisRepresentationBasics.trW e h).2 m)]
theorem paramChar_transport (e : y'.P = c • y.P) (h : AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr c y.k y'.k) (φ : Par y) :
    chP y' (resP y y' c φ) = restrictConjCharacter y'.W c (chP y φ) := funext fun g => by
  by_cases hg : g ∈ y'.W
  · have t : WeilDeligneTheory.tau weil y' g = WeilDeligneTheory.tau weil y (c⁻¹ * g * c) := Units.ext (by
      simp only [WeilDeligneTheory.tau, Units.val_mk0, nrm, AutomorphicRepresentationsGL.GaloisRepresentationBasics.trd e h g]
      rw [show GaloisComparison.qq y'.k y'.P = GaloisComparison.qq y.k y.P from AutomorphicRepresentationsGL.GaloisRepresentationBasics.residue_card_eq e h])
    rw [parameterCharacter_eq_invariant weil y', AutomorphicRepresentationsGL.GaloisRepresentationBasics.Z_tr e h φ _ hg, restrictConjCharacter_of_mem hg, parameterCharacter_eq_invariant weil y, t]
  · rw [parameterCharacter_eq_invariant weil y']
    exact (Z_not y' _ _ hg).trans (restrictConjCharacter_of_not_mem hg).symm
theorem ind_s (oa : WeilDeligneTheory.Ov x y a) (ob : WeilDeligneTheory.Ov x y b) (φ : Par y) :
    chP x (indP x y a φ) = chP x (indP x y b φ) := funext fun g => by
  have hd : (a⁻¹ * b)⁻¹ ∈ x.D := inv_mem (show a⁻¹ * b ∈ AutomorphyLiftingStatement.loc x.k x.P from
    ⟨mem_Dec.2 (by rw [mul_smul, ← ob.eq, oa.eq, inv_smul_smul]), (Gal x.k).mul_mem ((Gal x.k).inv_mem oa.mem) ob.mem⟩)
  by_cases hg : g ∈ x.W
  · have o' : WeilDeligneTheory.Ov x x (a⁻¹ * b)⁻¹ := ⟨le_rfl, hd.2, (mem_Dec.1 hd.1).symm⟩
    have m : ((a⁻¹ * b)⁻¹)⁻¹ * g * (a⁻¹ * b)⁻¹ ∈ x.W := (o'.memW weil).1 hg
    rw [← paramChar_conj (indP x y a φ) hd g, paramChar_induced oa, paramChar_induced ob, restrictConjCharacter_of_mem m, restrictConjCharacter_of_mem hg]
    congr 1
    simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
  · rw [paramChar_eq_zero_of_not_mem _ hg, paramChar_eq_zero_of_not_mem _ hg]
theorem reps_conj {S U S' U' : Subgroup G} {T : Type} {r' : T → G} (c : G) (hS : ∀ g, g ∈ S' ↔ c⁻¹ * g * c ∈ S)
    (hU : ∀ g, g ∈ U' ↔ c⁻¹ * g * c ∈ U) (h : Reps S' U' r') : Reps S U fun t => c⁻¹ * r' t * c where
  mem t := (hS _).1 (h.mem t)
  ex u hu := by
    obtain ⟨t, ht⟩ := h.ex (c * u * c⁻¹) ((hS _).2 (by simpa [mul_assoc] using hu))
    exact ⟨t, by simpa [mul_assoc] using (hU _).1 ht⟩
  inj t t' e := h.inj t t' ((hU _).2 (by simpa [mul_assoc] using e))
theorem paramChar_induced_conj (oy : WeilDeligneTheory.Ov x y s) (oy' : WeilDeligneTheory.Ov x y' s') (e : y'.P = c • y.P) (h : AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr c y.k y'.k)
    (hc : c ∈ Gal x.k) (φ : Par y) (φ' : Par y') (hφ : chP y' φ' = restrictConjCharacter y'.W c (chP y φ)) :
    chP x (indP x y' s' φ') = chP x (indP x y s φ) := by
  have o2 : WeilDeligneTheory.Ov x y' (c * s) := ⟨oy'.le, mul_mem hc oy.mem, by rw [e, mul_smul, ← oy.eq]⟩
  rw [ind_s oy' o2]
  obtain ⟨T, _, r', hr'⟩ := o2.reps weil
  have om : WeilDeligneTheory.Ov oy.mid y' c := ⟨oy'.le, hc, e⟩
  have hr : Reps (WW x.k y.P) y.W fun t => c⁻¹ * r' t * c :=
    reps_conj c (fun g => om.memW weil) (fun g => AutomorphicRepresentationsGL.GaloisRepresentationBasics.trW e h) hr'
  funext g
  rw [paramChar_induced o2, paramChar_induced oy, o2.ind_eq weil hr' (isWeilCharacter_iff.1 (recs.isWeilChar_paramChar φ')),
    oy.ind_eq weil hr (isWeilCharacter_iff.1 (recs.isWeilChar_paramChar φ))]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hφ, res_all e h]
  congr 1
theorem isobaricChar_point (x : Pt) (A : Isob x.k) : wI (PolarisedDeformation.pt x.k x.P x.max) A = wI x A := by
  obtain ⟨k, fd, v, P, m, ov⟩ := x
  have e : (WeilDeligneTheory.ptP k fd P m).v = v := IsDedekindDomain.HeightOneSpectrum.ext ov
  subst e
  rfl
theorem res_comp (o : WeilDeligneTheory.Ov x y s) (θ : G → ℂ) : restrictConjCharacter y.W 1 (restrictConjCharacter (WW x.k y.P) s θ) = restrictConjCharacter y.W s θ := funext fun g => by
  by_cases hg : g ∈ y.W
  · rw [restrictConjCharacter_of_mem hg, restrictConjCharacter_of_mem hg, inv_one, one_mul, mul_one, restrictConjCharacter_of_mem (o.leW weil hg)]
  · rw [restrictConjCharacter_of_not_mem hg, restrictConjCharacter_of_not_mem hg]
end ParameterRestrictionInduction₂
end LocalLanglandsCorrespondence
end
end
section
open NumberField Filter
open scoped Classical Pointwise
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc
namespace ParameterRestrictionInduction₂
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem tr_gal (C : CycExt k k' d s σ η) {u : G} (hu : u ∈ Gal k) : AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr u k' k' := by
  obtain ⟨ξ, h, -⟩ := C.hom
  have n : ∀ a b (ha : a ∈ Gal k) (hb : b ∈ Gal k), a ∈ Gal k' → b * a * b⁻¹ ∈ Gal k' := fun a b ha hb m => by
    have := (h (⟨b, hb⟩ * ⟨a, ha⟩ * ⟨b, hb⟩⁻¹)).1 (by
      rw [map_mul, map_mul, (h ⟨a, ha⟩).2 m, map_inv]; simp)
    simpa using this
  refine fun g => ⟨fun m => n g u (Gal_anti C.le m) hu m, fun m => ?_⟩
  have := n _ u⁻¹ (Gal_anti C.le m) ((Gal k).inv_mem hu) m
  simpa [mul_assoc] using this
end ParameterRestrictionInduction₂
end LocalLanglandsCorrespondence
end
end
section
open NumberField Filter
open scoped Classical Pointwise
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc
namespace ParameterRestrictionInduction₂
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem smooth_indFin (h : k ≤ k') {φ : ∀ w, Par (ptV k' w)} (H : ∀ w, SmP (φ w)) (v : AutomorphicTensorProduct.Pl k) : SmP (indFin h φ v) := fun a ha => by
  obtain ⟨w, -, hw⟩ := Multiset.mem_sum.1 ha
  exact smooth_parameter_induce (H w) a hw
end ParameterRestrictionInduction₂
end LocalLanglandsCorrespondence
end
end
