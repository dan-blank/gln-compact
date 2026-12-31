import Functoriality.SmallRank.AutomorphicForms.SatoTate.TemperedSystemExistence
import Functoriality.SmallRank.AutomorphicForms.FieldTransport.NumberFieldModels
import Functoriality.SmallRank.PadicGroups.JacquetExponents.Converse
import Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
import Functoriality.SmallRank.AutomorphicForms.SatoTate.ExactLifts
import Functoriality.SmallRank.AutomorphicForms.SatoTate.TemperedSystem
import Functoriality.SmallRank.Statements.SatoTate.SatakeClasses
import Functoriality.SmallRank.AutomorphicForms.Temperedness.CommutingEndomorphismGrowth
import Functoriality.SmallRank.LFunctions.Asai.Statement02
import Functoriality.SmallRank.Statements.BaseChangeAndInduction.Global
import Functoriality.SmallRank.LFunctions.RankinSelberg.Statements
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg
namespace FieldIsoTransport
theorem bind_map' {α β γ : Type} (S : Multiset α) (f : α → β) (g : β → Multiset γ) :
    (S.map f).bind g = S.bind fun x => g (f x) := by
  simp [Multiset.bind, Multiset.map_map]
theorem countPairing_map_of_injective {C D : Type} (f : C → D) (hf : Function.Injective f) (S T : Multiset C) :
    prC (S.map f) (T.map f) = prC S T := by
  unfold prC
  rw [Multiset.map_map]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun A _ => ?_)
  exact Multiset.count_map_eq_count' f T hf A
theorem ae_all {ι J : Type} (S : Multiset ι) (P : ι → J → Prop) (h : ∀ i ∈ S, ∀ᶠ v in cofinite, P i v) :
    ∀ᶠ v in cofinite, ∀ i ∈ S, P i v := by
  have := (Filter.eventually_all_finite (l := (cofinite : Filter J)) S.toFinset.finite_toSet (p := fun i v => P i v)).2
    fun i hi => h i (by simpa using hi)
  exact this.mono fun v hv i hi => hv i (by simpa using hi)
section
variable {K : Type} [Field K] [NumberField K]
theorem sph_ae (π : UC K) : ∀ᶠ v in cofinite, sph π v := by
  filter_upwards [(LocalHarmonicAnalysis.flathAll K π.1.1 π.1.2).unr] with v hv
  exact hv _ (satakeLocalComponentProperties_holds K π.1.1 π.1.2 v).2.1
theorem cusp_eq {n : ℕ} (π π' : Cusp K (Fin n)) (n0 : 0 < n)
    (h : ∀ᶠ v in cofinite, satR π v = satR π' v) : π = π' := by
  obtain ⟨e, k⟩ := RankinSelbergTheory.Main.isobaric_strong_multiplicity_one K 1 1 (fun _ => n) (fun _ => n) (fun _ => π) (fun _ => π') (fun _ => n0) (fun _ => n0) rfl (by
    filter_upwards [h, (LocalHarmonicAnalysis.flathAll K n π).unr, (LocalHarmonicAnalysis.flathAll K n π').unr] with v e a b
    obtain ⟨-, l, s, t⟩ := satakeLocalComponentProperties_holds K n π v
    obtain ⟨-, l', s', t'⟩ := satakeLocalComponentProperties_holds K n π' v
    obtain ⟨α, p⟩ := s.1 (a _ l)
    obtain ⟨α', p'⟩ := s'.1 (b _ l')
    exact ⟨fun _ => α, fun _ => α', fun _ => p, fun _ => p', by simp only [← t α p, ← t' α' p', e]⟩)
  obtain ⟨_, u⟩ := k 0
  exact LocalHarmonicAnalysis.multiplicityOne₄ K n _ _ u
theorem unitaryCusp_eq_of_satake_eventually_eq (x y : UC K) (hn : x.1.1 = y.1.1) (h : ∀ᶠ v in cofinite, sat x v = sat y v) : x = y := by
  obtain ⟨⟨n, π⟩, hp⟩ := x
  obtain ⟨⟨m, π'⟩, hp'⟩ := y
  obtain rfl : n = m := hn
  obtain rfl : π = π' := cusp_eq π π' hp.1 h
  rfl
end
section
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] {σ : k ≃+* K} {a : Pl K ≃ Pl k}
  {d : UC K → UC k} {u : UC k → UC K}
theorem ae_tr (a : Pl K ≃ Pl k) {P : Pl k → Prop} (h : ∀ᶠ w in cofinite, P w) : ∀ᶠ v in cofinite, P (a v) :=
  a.injective.tendsto_cofinite.eventually h
theorem ae_of_tr (a : Pl K ≃ Pl k) {P : Pl k → Prop} (h : ∀ᶠ v in cofinite, P (a v)) : ∀ᶠ w in cofinite, P w := by
  have := a.symm.injective.tendsto_cofinite.eventually h
  exact this.mono fun w hw => by simpa using hw
theorem rel_sat {x : UC k} {y : UC K} (hr : ClauseTransportFieldIso.Rel σ a x y) : ∀ᶠ v in cofinite, sat x (a v) = sat y v :=
  (sph_ae y).mono hr.hsat
theorem inj_d (hd : ∀ y, ClauseTransportFieldIso.Rel σ a (d y) y) : Function.Injective d := fun y y' h => by
  refine unitaryCusp_eq_of_satake_eventually_eq y y' ((hd y).hn.symm.trans (by rw [h]; exact (hd y').hn)) ?_
  filter_upwards [rel_sat (hd y), rel_sat (hd y')] with v e e'
  rw [← e, ← e', h]
theorem bind_d (hd : ∀ y, ClauseTransportFieldIso.Rel σ a (d y) y) (S : Multiset (UC K)) :
    ∀ᶠ v in cofinite, (S.map d).bind (sat · (a v)) = S.bind (sat · v) := by
  filter_upwards [ae_all S (fun y v => sat (d y) (a v) = sat y v) fun y _ => rel_sat (hd y)] with v h
  rw [bind_map']
  exact Multiset.bind_congr h
theorem bind_u (hu : ∀ x, ClauseTransportFieldIso.Rel σ a x (u x)) (S : Multiset (UC k)) :
    ∀ᶠ v in cofinite, (S.map u).bind (sat · v) = S.bind (sat · (a v)) := by
  filter_upwards [ae_all S (fun x v => sat x (a v) = sat (u x) v) fun x _ => rel_sat (hu x)] with v h
  rw [bind_map']
  exact Multiset.bind_congr fun x hx => (h x hx).symm
theorem temperedAE_transport_fieldIso (hd : ∀ y, ClauseTransportFieldIso.Rel σ a (d y) y) (y : UC K) (h : IsTemperedAlmostEverywhere₄ y) : IsTemperedAlmostEverywhere₄ (d y) := by
  refine ae_of_tr a ?_
  filter_upwards [h, rel_sat (hd y)] with v t e
  exact ⟨((hd y).hsph v).2 t.1, fun z hz => t.2 z (e ▸ hz)⟩
theorem qPair_transport (hd : ∀ y, ClauseTransportFieldIso.Rel σ a (d y) y) (H : SatakeTensorDeterminesPairing k) : SatakeTensorDeterminesPairing K := fun S T S' T' h => by
  have := H (S.map d) (T.map d) (S'.map d) (T'.map d) (ae_of_tr a (by
    filter_upwards [h, bind_d hd S, bind_d hd T, bind_d hd S', bind_d hd T'] with v e e1 e2 e3 e4
    rw [e1, e2, e3, e4, e]))
  simpa only [countPairing_map_of_injective d (inj_d hd)] using this
theorem temperedTensorProducts_of_fieldIso (hd : ∀ y, ClauseTransportFieldIso.Rel σ a (d y) y) (hu : ∀ x, ClauseTransportFieldIso.Rel σ a x (u x)) (H : TemperedTensorProducts k) : TemperedTensorProducts K := fun A B hA hB => by
  obtain ⟨S, h1, h2⟩ := H (d A) (d B) (temperedAE_transport_fieldIso hd A hA) (temperedAE_transport_fieldIso hd B hB)
  refine ⟨S.map u, ?_, fun τ => ?_⟩
  · filter_upwards [bind_u hu S, ae_tr a h1, rel_sat (hd A), rel_sat (hd B)] with v e1 e2 e3 e4
    rw [e1, e2, e3, e4]
  · have := h2 (τ.comp (σ : k →+* K))
    rw [(hd A).hinf, (hd B).hinf] at this
    rw [← this, bind_map']
    exact Multiset.bind_congr fun x _ => ((hu x).hinf τ).symm
theorem nice_tr (hN : ∀ v, PlaceNorm₃ k (a v) = PlaceNorm₃ K v) {c : Pl k → Multiset ℂ} {c' : Pl K → Multiset ℂ}
    (h : ∀ᶠ v in cofinite, c (a v) = c' v) (m : ℕ) (H : Nice (PlaceNorm₃ k) c m) : Nice (PlaceNorm₃ K) c' m := by
  unfold Nice at *
  obtain ⟨S0, hS0⟩ := eventually_atTop.1 H
  have hf := Filter.eventually_cofinite.1 h
  refine eventually_atTop.2 ⟨hf.toFinset ∪ S0.map a.symm.toEmbedding, fun S hS => ?_⟩
  obtain ⟨f, f1, f2⟩ := hS0 (S.map a.toEmbedding) (fun w hw => by
    have : a.symm w ∈ S := hS (Finset.mem_union_right _ (Finset.mem_map.2 ⟨w, hw, rfl⟩))
    exact Finset.mem_map.2 ⟨_, this, by simp⟩)
  refine ⟨f, f1, fun s hs => ?_⟩
  let e : {v // v ∉ S} ≃ {w // w ∉ S.map a.toEmbedding} := a.subtypeEquiv fun v => by simp
  have := (e.hasProd_iff).2 (f2 s hs)
  convert this using 2 with v
  have hv : c (a v.1) = c' v.1 := by
    by_contra hc
    exact v.2 (hS (Finset.mem_union_left _ (by simpa using hc)))
  simp only [Function.comp_def, e, Equiv.subtypeEquiv_apply, hv, hN]
end
end FieldIsoTransport
end CyclicBaseChange
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg
open FieldIsoTransport in
theorem temperedCalculusTransport_holds : TemperedCalculusTransport := fun T k K _ _ _ _ σ ⟨h1, h2, ⟨o, ho⟩, h4, h5, h6⟩ => by
  obtain ⟨a, hq, hd, hu⟩ := ClauseTransportFieldIso.setup T σ
  choose d hd using hd
  choose u hu using hu
  have hN : ∀ v, PlaceNorm₃ k (a v) = PlaceNorm₃ K v := fun v => by
    have := hq v
    unfold q at this
    exact_mod_cast this
  refine ⟨temperedTensorProducts_of_fieldIso hd hu h1, qPair_transport hd h2, ⟨u o, ?_⟩, fun A => ⟨?_, ?_⟩, fun A h => ?_, (transportAlongFieldIso_holds T k K σ).2.1 h6⟩
  · filter_upwards [ae_tr a ho, rel_sat (hu o)] with v e1 e2
    rw [← e2, e1]
  · obtain ⟨B, hB⟩ := (h4 (d A)).1
    refine ⟨u B, ?_⟩
    filter_upwards [ae_tr a hB, rel_sat (hu B), rel_sat (hd A)] with v e1 e2 e3
    rw [← e2, e1, e3]
  · obtain ⟨B, hB⟩ := (h4 (d A)).2
    refine ⟨u B, ?_⟩
    filter_upwards [ae_tr a hB, rel_sat (hu B), rel_sat (hd A)] with v e1 e2 e3
    rw [← e2, e1, e3]
  · refine nice_tr hN (rel_sat (hd A)) 0 (h5 (d A) ?_)
    rcases h with h | ⟨hne, r, r0, hr⟩
    · exact Or.inl (by rw [(hd A).hn]; exact h)
    · refine Or.inr ⟨fun hc => hne ?_, r, r0, ae_of_tr a ?_⟩
      · filter_upwards [ae_tr a hc, rel_sat (hd A)] with v e1 e2
        rw [← e2, e1]
      · filter_upwards [hr, rel_sat (hd A)] with v e1 e2
        rw [e2]
        exact e1
namespace FieldIsoTransport
theorem norm_prod (s : Multiset ℂ) (h : ∀ z ∈ s, ‖z‖ = 1) : ‖s.prod‖ = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul, h a (Multiset.mem_cons_self a s),
      ih fun z hz => h z (Multiset.mem_cons_of_mem hz), one_mul]
theorem lift {α : Type} {p : α → Prop} (S : Multiset α) (h : ∀ x ∈ S, p x) :
    ∃ S' : Multiset {x // p x}, S'.map Subtype.val = S :=
  ⟨S.attach.map fun x => ⟨x.1, h x.1 x.2⟩, by
    rw [Multiset.map_map]
    exact Multiset.attach_map_val S⟩
theorem norm_eq_one_of_mem_tensor {s t : Multiset ℂ} {z : ℂ} (hs : ∀ z ∈ s, ‖z‖ = 1) (ht : ∀ z ∈ t, ‖z‖ = 1) (h : z ∈ tn s t) : ‖z‖ = 1 := by
  obtain ⟨a, ha, h⟩ := Multiset.mem_bind.1 h
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 h
  rw [norm_mul, hs a ha, ht b hb, one_mul]
end FieldIsoTransport
open FieldIsoTransport in
theorem sysOf : SysOf := fun hD hU hR K _ _ ⟨hT, hP, ⟨o, ho⟩, hO, hN, h3⟩ => by
  obtain ⟨R1, -⟩ := hR hU K
  have tp : ∀ π : UC K, (∀ᶠ v in cofinite, ∀ z ∈ sat π v, ‖z‖ = 1) → IsTemperedAlmostEverywhere₄ π := fun π h => by
    filter_upwards [h, (R1 π).2.2] with v a b
    exact ⟨b, a⟩
  choose dl hdl using fun A => (hO A).1
  choose dt hdt using fun A => (hO A).2
  have tone : IsTemperedAlmostEverywhere₄ o := tp o (by
    filter_upwards [ho] with v e z hz
    rw [e, Multiset.mem_singleton] at hz
    simp [hz])
  have tdl : ∀ A, IsTemperedAlmostEverywhere₄ A → IsTemperedAlmostEverywhere₄ (dl A) := fun A h => tp _ (by
    filter_upwards [hdl A, h] with v e t z hz
    rw [e] at hz
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    rw [norm_inv, t.2 y hy, inv_one])
  have tdt : ∀ A, IsTemperedAlmostEverywhere₄ A → IsTemperedAlmostEverywhere₄ (dt A) := fun A h => tp _ (by
    filter_upwards [hdt A, h] with v e t z hz
    rw [e, Multiset.mem_singleton] at hz
    rw [hz]
    exact norm_prod _ t.2)
  have hten : ∀ A B : {π : UC K // IsTemperedAlmostEverywhere₄ π}, ∃ S : Multiset {π : UC K // IsTemperedAlmostEverywhere₄ π},
      (∀ᶠ v in cofinite, S.bind (fun c => sat c.1 v) = tn (sat A.1 v) (sat B.1 v)) ∧
      ∀ τ, S.bind (fun c => inf c.1 τ) = (inf A.1 τ).bind fun z => (inf B.1 τ).map (z + ·) := fun A B => by
    obtain ⟨S0, h1, h2⟩ := hT A.1 B.1 A.2 B.2
    obtain ⟨S, rfl⟩ := lift (p := IsTemperedAlmostEverywhere₄) S0 fun p hp => tp p (by
      filter_upwards [h1, A.2, B.2] with v e a b z hz
      exact norm_eq_one_of_mem_tensor a.2 b.2 (e ▸ Multiset.mem_bind.2 ⟨p, hp, hz⟩))
    refine ⟨S, ?_, fun τ => ?_⟩
    · simpa only [bind_map'] using h1
    · simpa only [bind_map'] using h2 τ
  choose tt ht1 ht2 using hten
  have uno : ∀ A : UC K, (∀ᶠ v in cofinite, sat A v = {1}) → A = o := fun A hc => by
    have := hP {A} {o} {A} {A} (by
      filter_upwards [hc, ho] with v e1 e2
      simp [e1, e2])
    simpa [prC, Multiset.count_singleton] using this
  exact ⟨{
    C := {π : UC K // IsTemperedAlmostEverywhere₄ π}
    rk := fun A => A.1.1.1
    sa := fun A => sat A.1
    inf := fun A => inf A.1
    one := ⟨o, tone⟩
    dual := fun A => ⟨dl A.1, tdl _ A.2⟩
    det := fun A => ⟨dt A.1, tdt _ A.2⟩
    ten := tt
    pos := fun A => A.1.2.1
    card := fun A => by
      filter_upwards [A.2] with v t
      exact ⟨(R1 A.1).2.1 v t.1, t.2⟩
    cardInfEqRank := fun A τ => (R1 A.1).1 τ
    one_sa := ho
    dual_sa := fun A => hdl A.1
    det_sa := fun A => hdt A.1
    tensor_satake := ht1
    tensorProductInf := ht2
    pair := fun S T S' T' h => by
      have := hP (S.map Subtype.val) (T.map Subtype.val) (S'.map Subtype.val) (T'.map Subtype.val)
        (by simpa only [bind_map'] using h)
      simpa only [countPairing_map_of_injective _ Subtype.val_injective] using this
    nice := fun A h => hN A.1 (h.imp id fun ⟨hne, r⟩ => ⟨fun hc => hne (Subtype.ext (uno A.1 hc)), r⟩)
    up := fun A => by
      obtain ⟨f, h1, h2, h4⟩ := hU K A.1
      exact ⟨f, h1, (R1 A.1).2.2.mono h2, h4⟩
    dn := fun f hf => by
      obtain ⟨π, h1, h2, h4, -, -⟩ := hD K f
      refine ⟨⟨π, ?_⟩, h1, fun v a ha => (h2 v a ha).2, h4⟩
      filter_upwards [hf] with v hv
      obtain ⟨a, s, n⟩ := hv
      obtain ⟨p, e⟩ := h2 v a s
      exact ⟨p, fun z hz => n z (e ▸ hz)⟩
    tmp := fun f h5 hu => by
      obtain ⟨π, h1, h2, -⟩ := hD K f
      have t := h3 π (h1 ▸ h5)
      filter_upwards [hu] with v hv
      obtain ⟨a, s⟩ := hv
      obtain ⟨p, e⟩ := h2 v a s
      exact ⟨a, s, fun z hz => ((t.1 v p).2 z (e ▸ hz))⟩ }⟩
end CyclicBaseChange
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg
namespace SchurWeightsMonoidAlgebra
open CharactersWithLocalConditions (Fld)
open FieldIsoTransport
theorem strong_multiplicity_one_of_qPair {K : Type} [Field K] [NumberField K] (hP : SatakeTensorDeterminesPairing K) (S T : Multiset (UC K))
    (h : ∀ᶠ v in cofinite, S.bind (sat · v) = T.bind (sat · v)) : S = T :=
  TemperedSystemBasics.multiset_eq_of_prC_eq S T (hP S S S T (h.mono fun v e => by rw [e])) (hP S T T T (h.mono fun v e => by rw [e]))
section
variable {k : Fld} [NumberField k]
theorem isobaricSatake_singleton_unitary (P : UC k) (v : AutomorphicTensorProduct.Pl k) : ArtinSatoTate.saI {P} v = sat P v := by
  simp only [ArtinSatoTate.saI, Multiset.singleton_bind]; rfl
theorem isobaricArchimedeanParam_singleton (P : UC k) (τ : k →+* ℂ) : A.inI {P} τ = inf P τ := by
  simp only [A.inI, Multiset.singleton_bind]
theorem sp1 (P : UC k) (v : AutomorphicTensorProduct.Pl k) (h : sph P v) : A.AllSphericalAt {P} v := fun π hπ => by
  rw [Multiset.mem_singleton] at hπ
  exact hπ ▸ h
end
theorem exactCalculus_of_tempered_calculus (hT : A.TensorProductExists₃) (hD : A.Dua) (k : Fld) [NumberField k] (hk : TotallyRealFunctoriality.IsTotallyRealOrCM₂ k) (hQ : TemperedCalculus k) : ExactCalculus k := by
  obtain ⟨d1, d2, ⟨o1, o2, -⟩, -, -⟩ := hD k
  refine ⟨fun P Q hP hQ' => ?_, fun P => ⟨?_, ?_⟩, ⟨UC.one k, o1, o2⟩, strong_multiplicity_one_of_qPair hQ.2.1, hQ.2.2.2.2.2⟩
  · obtain ⟨C, h1, h2⟩ := hT k hk {P} {Q} (hP.mono fun v t z hz => t.2 z (by rwa [isobaricSatake_singleton_unitary] at hz))
    refine ⟨C, fun v a b => ?_, fun τ => ?_⟩
    · obtain ⟨c1, c2⟩ := h1 v (sp1 P v a) (sp1 Q v b)
      rw [isobaricSatake_singleton_unitary, isobaricSatake_singleton_unitary] at c2
      exact ⟨c1, c2⟩
    · have := h2 τ
      rw [isobaricArchimedeanParam_singleton, isobaricArchimedeanParam_singleton] at this
      exact this
  · obtain ⟨B, -, b1, b2⟩ := d1 P
    exact ⟨B, fun v s => ⟨(b1 v).1.2 s, (b1 v).2 s⟩, b2⟩
  · obtain ⟨B, -, b1, b2⟩ := d2 P
    exact ⟨B, b1, b2⟩
section
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K]
theorem exactCalculus_transport (Tt : Tr) (σ : k ≃+* K) (H : ExactCalculus k) : ExactCalculus K := by
  obtain ⟨a, hq, hd, hu⟩ := ClauseTransportFieldIso.setup Tt σ
  choose d hd using hd
  choose u hu using hu
  obtain ⟨h1, h2, ⟨o, ho, hoi⟩, h4, h5⟩ := H
  refine ⟨fun P Q hP hQ => ?_, fun P => ⟨?_, ?_⟩, ⟨u o, fun v => ?_, fun τ => ?_⟩, fun S T h => ?_, ClauseTransportFieldIso.r3 hd h5⟩
  · obtain ⟨S, s1, s2⟩ := h1 (d P) (d Q) (temperedAE_transport_fieldIso hd P hP) (temperedAE_transport_fieldIso hd Q hQ)
    refine ⟨S.map u, fun v p1 q1 => ?_, fun τ => ?_⟩
    · obtain ⟨c1, c2⟩ := s1 (a v) (((hd P).hsph v).2 p1) (((hd Q).hsph v).2 q1)
      refine ⟨fun D hD => ?_, ?_⟩
      · obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hD
        exact ((hu x).hsph v).1 (c1 x hx)
      · rw [bind_map', ← (hd P).hsat v p1, ← (hd Q).hsat v q1, ← c2]
        exact Multiset.bind_congr fun x hx => ((hu x).hsat v (((hu x).hsph v).1 (c1 x hx))).symm
    · have := s2 (τ.comp (σ : k →+* K))
      rw [(hd P).hinf, (hd Q).hinf] at this
      rw [← this, bind_map']
      exact Multiset.bind_congr fun x _ => ((hu x).hinf τ).symm
  · obtain ⟨B, b1, b2⟩ := (h2 (d P)).1
    refine ⟨u B, fun v s => ?_, fun τ => ?_⟩
    · obtain ⟨c1, c2⟩ := b1 (a v) (((hd P).hsph v).2 s)
      have p := ((hu B).hsph v).1 c1
      exact ⟨p, by rw [← (hu B).hsat v p, c2, (hd P).hsat v s]⟩
    · rw [← (hu B).hinf τ, b2, (hd P).hinf]
  · obtain ⟨B, b1, b2⟩ := (h2 (d P)).2
    refine ⟨u B, fun v s => ?_, fun τ => ?_⟩
    · obtain ⟨c1, c2⟩ := b1 (a v) (((hd P).hsph v).2 s)
      have p := ((hu B).hsph v).1 c1
      exact ⟨p, by rw [← (hu B).hsat v p, c2, (hd P).hsat v s]⟩
    · rw [← (hu B).hinf τ, b2, (hd P).hinf]
  · have p := ((hu o).hsph v).1 (ho (a v)).1
    exact ⟨p, by rw [← (hu o).hsat v p, (ho _).2]⟩
  · rw [← (hu o).hinf τ, hoi]
  · refine Multiset.map_injective (inj_d hd) (h4 _ _ (ae_of_tr a ?_))
    filter_upwards [h, bind_d hd S, bind_d hd T] with v e e1 e2
    rw [e1, e2, e]
end
end SchurWeightsMonoidAlgebra
end CyclicBaseChange
end
end
section
open NumberField
noncomputable section
namespace CyclicBaseChange
theorem xEx : XEx := fun hT hD Tt hM hC hQ _ F _ _ hF => by
  obtain ⟨k, nk, hk, ⟨σ⟩⟩ := hM hC F hF
  exact SchurWeightsMonoidAlgebra.exactCalculus_transport Tt σ (SchurWeightsMonoidAlgebra.exactCalculus_of_tempered_calculus hT hD k hk (hQ k hk))
end CyclicBaseChange
end
end
section
open NumberField Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
namespace ConjugateFormsLocal
open RamanujanSelberg
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
variable {F : Type} [Field F] [NumberField F] {k : CharactersWithLocalConditions.Fld} [NumberField k]

theorem loc (hP : CyclicBaseChange.A.PlK) (x : AutomorphicRepresentationsGL.UC k) {w : Pl k} (h : sph x w) :
    AutomorphicTensorProduct.sat (x.1.2.loc w) = sat x w ∧ ∀ z ∈ sat x w, z ≠ 0 :=
  have p := ((hP k).2.2 x).2 w h
  ⟨p.1, fun z hz => p.2.2 z (p.1 ▸ hz)⟩

theorem jb (hD : DnF) (hT : Tr) (hE : BaseChangeAndInduction.LocalExponentBounds) (hP : CyclicBaseChange.A.PlK) (σ : k ≃+* F) (f : Form F) (v : Pl F)
    (a : Multiset ℂ) (h : Sat v f.φ a) : JacquetShalikaBound₃ (q v) a := by
  obtain ⟨π, -, hs, -⟩ := hD F f
  obtain ⟨h1, h2⟩ := hs v a h
  obtain ⟨A, hq, hd, -⟩ := ClauseTransportFieldIso.setup hT σ
  obtain ⟨x, hx⟩ := hd π
  have s1 : sph x (A v) := (hx.hsph v).2 h1
  have s2 : sat x (A v) = a := (hx.hsat v h1).trans h2
  obtain ⟨l1, l2⟩ := loc hP x s1
  have e := (hE k x.1.1 x.1.2 (A v) x.2.1 x.2.2).1 s1
  rw [l1, s2] at e
  rw [← hq v]
  refine ⟨fun z hz => ⟨l2 z (s2 ▸ hz), (e.1 z hz).1, (e.1 z hz).2⟩, e.2⟩


end ConjugateFormsLocal
end SchurFunctorLifts
end
end
