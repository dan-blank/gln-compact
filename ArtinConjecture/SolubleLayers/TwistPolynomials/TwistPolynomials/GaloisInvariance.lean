import ArtinConjecture.SolubleLayers.TwistPolynomials.TwistPolynomials.Coefficients
import ArtinConjecture.SolubleLayers.TwistPolynomials.Dominance.AdditiveCharacters
namespace ArtinSoluble.G
open R Iwasawa
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {C : Ctx D} {L L' : LimitField p} {ι : Type} {χ χ' η : C.UnitValuedFunctions} {w : ι → Place p}
  {c : ι → ι} {v : Place p}
namespace Calc
variable {g x : 𝔾 p} {s : ℤ} {T T' : Set (Place p)} {ψ : Cl L.toSubgroup T' →ₜ* Cl L.toSubgroup T}
variable (D L g s) in
structure Sym : Prop where
  reached : Reached D L
  nm : Fld.NormalisesLimitField L g
  kind : g ∈ D.K ∧ s = 1 ∨ g = D.c ∧ s = -1
variable (L g s T T' ψ) in
structure Tr : Prop where
  mem : ∀ v, g • v ∈ T' ↔ v ∈ T
  eq : ∀ x ∈ L, ψ (cl L.toSubgroup T' (g * x * g⁻¹)) = cl L.toSubgroup T x ^ s
variable (C L g s T) in
def Inv : Prop := ∀ T' ψ, Tr L g s T T' ψ → ∀ e, Associated (C.I.Θ e false L T) (push _ ψ (C.I.Θ e false L T'))

namespace Sym
variable (y : Sym D L g s)
include y
theorem mem_Kc₂ : g ∈ D.Kc := y.kind.elim (fun h => D.setting_le_conjugationFixedField h.1) fun h => h.1 ▸ D.conjugation_mem_conjugationFixedField
theorem sign : s = 1 ∨ s = -1 := y.kind.imp (·.2) (·.2)
theorem all {P : 𝔾 p → Prop} (h : ∀ x ∈ L, P (g * x * g⁻¹)) : ∀ x ∈ L, P x :=
  (MulAut.conj g).surjective.forall.2 fun x k => h x ((y.nm x).1 k)
theorem ext {ψ' : Cl L.toSubgroup T' →ₜ* Cl L.toSubgroup T} (h : ∀ x ∈ L.toSubgroup, ψ (cl L.toSubgroup T' (g * x * g⁻¹)) = ψ' (cl L.toSubgroup T' (g * x * g⁻¹))) : ψ = ψ' :=
  DFunLike.ext _ _ ((toCl_surjective _ _).forall.2 fun x => by rw [← cl_coe]; exact y.all (P := fun x => ψ (cl L.toSubgroup T' x) = ψ' (cl L.toSubgroup T' x)) h x x.2)
theorem exists_tr (m : ∀ v, g • v ∈ T' ↔ v ∈ T) : ∃ ψ, Tr L g s T T' ψ := by
  obtain ⟨ψ, h⟩ : ∃ ψ : Cl L.toSubgroup T' →ₜ* Cl L.toSubgroup T, ∀ x ∈ L, ψ (cl L.toSubgroup T' (g * x * g⁻¹)) = cl L.toSubgroup T x :=
    ⟨Cl.conj g⁻¹ (fun x h => (y.nm _).1 (by simpa [mul_assoc] using h)) fun v h => by simpa using (m _).2 h,
      fun x h => by rw [Cl.conj_cl _ _ ((y.nm x).2 h)]; simp [mul_assoc]⟩
  exact ⟨⟨(zpowGroupHom s).comp ψ.toMonoidHom, ψ.continuous.zpow s⟩, m, fun x k => congrArg (· ^ s) (h x k)⟩
theorem exists_tr' (T) : ∃ T' ψ, Tr L g s T T' ψ := ⟨{v | g⁻¹ • v ∈ T}, y.exists_tr (by simp)⟩
theorem level (t : Tr L g s T T' ψ) (h : IsLevel L T) : IsLevel L T' :=
  ⟨⟨y.all fun x hx => (MulAction.surjective g).forall.2 fun v => by simpa [mul_smul, t.mem] using h.stable x hx v,
    h.finite.subset (Set.image_subset_iff.2 fun v k => ⟨g⁻¹ • v, (t.mem _).1 (by simpa using k), by simp⟩)⟩,
    fun v k => by simpa using (t.mem (g⁻¹ • v)).2 (h.2 (by simpa using k))⟩
theorem R_sub (t : Tr L g s T T' ψ) (h : D.R ⊆ T) : D.R ⊆ T' := fun v k => by
  simpa using (t.mem _).2 (h (D.R_primeSet.stable _ (D.basicData_Kc_le_F (inv_mem y.mem_Kc₂)) v k))
theorem mark (t : C.Through L χ v) : deg D.K L (g • v) = deg D.K L v ∧ (C.mark L (g • v)).φ = g * (C.mark L v).φ * g⁻¹ ∧
    (C.mark L (g • v)).τ = g * (C.mark L v).τ ^ s * g⁻¹ ∧ C.root (g • v) = C.root v ^ s := by
  refine and_assoc.1 ⟨Char.mark_φ_smul y.1.le_K t.line (t.line.smul y.mem_Kc₂) t.unram y.mem_Kc₂ y.nm, ?_⟩
  obtain ⟨h, rfl⟩ | ⟨rfl, rfl⟩ := y.kind
  · simp [Ctx.mark, C.τ_smul t.line g h, C.root_smul t.line g h]
  · simp [Ctx.mark, C.τ_c t.line, C.root_c t.line]

variable (k : ∀ x ∈ L, χ' (g * x * g⁻¹) = χ x ^ s)
include k
theorem unr (u : C.Unr L χ v) : C.Unr L χ' (g • v) := fun x a b =>
  y.all (P := fun x => x ∈ (g • v).I → χ' x = 1) (fun x b a => by rw [k x b, u x (by simpa using a) b, one_zpow]) x b a
theorem through (t : C.Through L χ v) : C.Through L χ' (g • v) := by
  obtain ⟨a, b, -, c⟩ := y.mark t
  refine ⟨t.line.smul y.mem_Kc₂, y.nm.I_le.2 t.unram, y.unr k t.unr, ?_⟩
  rw [a, b, c, k _ (C.mark_isDeep y.1.le_K t.1 t.2).isFrob.1, ← zpow_natCast, zpow_comm, zpow_natCast, ← mul_zpow, t.eq, one_zpow]
theorem nondeg (h : C.Nondeg L χ) : C.Nondeg L χ' := by
  obtain ⟨x, a, b, c, n⟩ := h
  have ξ : ∀ j, D.ξ (D.act g j) (g * x * g⁻¹) = D.ξ j x ^ s := fun j => by
    obtain ⟨h, rfl⟩ | ⟨rfl, rfl⟩ := y.kind
    · simp [D.ξ_conj h b]
    · simp [D.ξ_c _ x (D.K1_le_K b)]
  refine ⟨_, (y.nm x).2 a, (Fld.nm_of_mem_Kc y.mem_Kc₂ x).2 b, by simp [c], ?_⟩
  have : ∀ j, Char.wt χ j x ^ s = Char.wt χ' (D.act g j) (g * x * g⁻¹) := fun j => by
    rcases y.sign with rfl | rfl <;> simp [Char.wt, ξ, k x a, mul_comm]
  simp only [Char.wt_eq] at n ⊢
  rw [← Fintype.prod_bijective _ (Fld.act_surj y.mem_Kc₂).bijective_of_finite _ (Char.wt χ' · _) this, Finset.prod_zpow]
  rcases y.sign with rfl | rfl
  exacts [by rwa [zpow_one], by rwa [zpow_neg_one, inv_ne_one]]
theorem point (t : Tr L g s T T' ψ) {f} (h : C.IsPoint L false T χ f) : C.IsPoint L false T' χ' (f.comp (push _ ψ)) :=
  ⟨y.level t h.1, y.R_sub t h.2, nofun, h.small.imp fun _ h => ⟨h.1, fun _ => h.2 _⟩, y.all fun x hx => by
    have : (f.toMonoidHom.comp (of _)).toHomUnits (cl L.toSubgroup T x) = χ x := Units.ext (h.eq x hx)
    rw [AlgHom.comp_apply, push_of, t.eq x hx, cond_false, k x hx, ← this, ← map_zpow]; rfl⟩

open PowerSeries in
omit k in
theorem coeff_zpow {G B : Type} [Group G] [CommRing B] (F : G →* B⟦X⟧) {a : G} {z : B} (h : coeff 1 (F a) = -(constantCoeff (F a) * z)) :
    coeff 1 (F (a ^ s)) = -(constantCoeff (F (a ^ s)) * (s * z)) := by
  rcases y.sign with rfl | rfl
  · simpa using h
  have e : F a * F a⁻¹ = 1 := by rw [← map_mul]; simp
  have e0 := congrArg constantCoeff e
  have e1 := congrArg (coeff 1) e
  simp [coeff_one_mul, h] at e0 e1 ⊢
  linear_combination constantCoeff (F a⁻¹) * e1 - (coeff 1 (F a⁻¹) - constantCoeff (F a⁻¹) * z) * e0

theorem transport [Fintype ι] [DecidableEq ι] (r : C.Reg L χ) (hχ : C.IsChar L χ)
    (big : ∀ T, IsLevel L T → D.R ⊆ T → (∀ v ∈ T, v ∉ D.pR → C.Unr L χ v → v.IsDeep L) →
      ∃ Q, IsPrimeSet L Q ∧ (∀ v ∈ Q, C.Moves L χ v) ∧ Inv C L g s (T ∪ Q))
    (d : Distinct L w) (t : ∀ i, C.Through L χ (w i)) :
    C.Reg L χ' ∧ ∀ e J, C.A L χ' (fun i => g • w i) e J = s ^ J.card * C.A L χ w e J := by
  obtain ⟨b, S, f, h, u, -, n⟩ := Calc.point r (isPrimeSet_empty _) nofun
  obtain rfl := (meet hχ.choose_spec.choose_spec h).1
  have r' : C.Reg L χ' := by
    obtain ⟨Q, hQ, m, inv⟩ := big S h.1 h.2 (fun v a b c => (n b c id a).elim)
    obtain ⟨T', ψ, tr⟩ := y.exists_tr' (S ∪ Q)
    have h := up h (h.1.union hQ) Set.subset_union_left
    exact ⟨r.1, y.nondeg k r.2, _, _, _, y.point k tr h, fun e => by
      rw [AlgHom.comp_apply]; exact ((inv _ _ tr e).map _).isUnit (r.isUnit h (fun v a b c => m v (a.resolve_left (n b c id))) e)⟩
  refine ⟨r', fun e => ?_⟩
  have nS := fun i => n (line_notMem (t i).1) (t i).unr id
  have th := Calc.through h r.1 r.2 d t nS e
  obtain ⟨T, hT, le, wT, free, inv, un⟩ : ∃ T, IsLevel L T ∧ S ⊆ T ∧ (∀ i, w i ∈ T) ∧ System.IsFree L T (fun i => C.mark L (w i)) ∧ Inv C L g s T ∧
      IsUnit (f ((C.I.sys e false L r.1.le_K).eul S (T \ (S ∪ ⋃ i, (w i).prime L)))) := by
    obtain ⟨U, hU, le, un, free⟩ := th.toKuriharaRichHypotheses.exists_free (h.1.union (System.isPrimeSet_iUnion w)) Set.subset_union_left
    obtain ⟨Q, hQ, m, inv⟩ := big U hU (fun _ a => le (.inl (h.2 a))) (fun v a b c => by_contra fun z => z (un v ⟨a, fun a => by
      obtain ⟨i, x, hx, rfl⟩ := Set.mem_iUnion.1 (a.resolve_left (n b c id)); exact z ((th.deep i).deep.smul hx)⟩).1)
    have wU : ∀ i, w i ∈ S ∪ ⋃ i, (w i).prime L := fun i => (.inr (Set.mem_iUnion.2 ⟨i, Place.mem_prime_self _ _⟩))
    exact ⟨_, hU.union hQ, fun _ a => .inl (le (.inl a)), fun i => .inl (le (wU i)), (free _ th.deep wU th.inj).mono Set.subset_union_left, inv,
      System.isUnit_eul _ f.toRingHom fun v a φ fr => a.1.elim (fun b => (un v ⟨b, a.2⟩).2 φ fr) fun b => h.isUnit_euler r.1 (a.2 ∘ .inl) (m v b) fr e⟩
  obtain ⟨S', ψ, tS⟩ := y.exists_tr' S
  obtain ⟨T', Ψ, tT⟩ := y.exists_tr' T
  have le' : S' ⊆ T' := (MulAction.surjective g).forall.2 fun v a => (tT.mem v).2 (le ((tS.mem v).1 a))
  have sq : ∀ r, System.lower L.toSubgroup C.X.Λ le (push _ Ψ r) = push _ ψ (System.lower L.toSubgroup C.X.Λ le' r) := fun r => by
    simp only [System.lower, push_push]
    exact congrArg (push _ · r) (y.ext fun x hx => by simp [tS.eq x hx, tT.eq x hx])
  have h' := y.point k tS h
  have d' : Distinct L fun i => g • w i := fun i j ⟨x, a, b⟩ =>
    d i j ⟨g⁻¹ * x * g, (y.nm _).1 (by simpa [mul_assoc] using a), by rw [mul_smul, mul_smul, inv_smul_eq_iff]; exact b⟩
  have t' := fun i => y.through k (t i)
  have nS' := fun i => mt (tS.mem _).1 (nS i)
  have th' := Calc.through h' r.1 r'.2 d' t' nS' e
  obtain ⟨z, hz⟩ := inv _ _ tT e
  have l := fun F a b => ((r.isKurihara_iff h d t nS e _).2 fun _ => rfl).lead th (k := le) hT wT (F := F) (x := a) (y := b)
  have l' := fun F a b => ((r'.isKurihara_iff h' d' t' nS' e _).2 fun _ => rfl).lead th' (k := le') (y.level tT hT)
    (fun i => (tT.mem _).2 (wT i)) (F := F) (x := a) (y := b)
  have out : ∀ (c m : C.O) (A : Finset ι → C.O) a b, c * Expansion.form (fun J => m * A J) a b = c * m * Expansion.form A a b := by
    simp [Expansion.form, Finset.mul_sum, mul_assoc]
  simp only [out] at l l'
  obtain ⟨c, hc, l⟩ : ∃ c, IsUnit c ∧ ∀ F a b, System.IsArc (fun i => C.mark L (w i)) f.toRingHom le F a b →
      Expansion.Lead (Fintype.card ι) (F (C.I.Θ e false L T)) (c * Expansion.form (C.A L χ w e) a b) :=
    ⟨_, ((IsUnit.prod_univ_iff.2 th.simple).mul un).mul (u e), l⟩
  obtain ⟨c', l'⟩ : ∃ c, ∀ F a b, System.IsArc (fun i => C.mark L (g • w i)) (f.comp (push _ ψ)).toRingHom le' F a b →
      Expansion.Lead (Fintype.card ι) (F (C.I.Θ e false L T')) (c * Expansion.form (C.A L χ' (fun i => g • w i) e) a b) := ⟨_, l'⟩
  have key : (fun J => c' * s ^ Jᶜ.card * C.A L χ' (fun i => g • w i) e J) = fun J => f (System.lower L.toSubgroup C.X.Λ le z) * c * C.A L χ w e J := by
    refine Expansion.form_injective fun a b => ?_
    obtain ⟨F, arc, -⟩ := free.exists_arc hT le f.toRingHom a b
    obtain ⟨q, q1, q2⟩ := l F a b arc
    have := (l' (F.comp (push _ Ψ).toRingHom) a (fun i => s * b i) ⟨fun r => (arc.const _).trans (congrArg f (sq r)),
      fun a => by simpa using arc.alg a, fun i => ?_, fun i => ?_⟩).unique ⟨F z * q, (congrArg F hz).symm.trans (by rw [map_mul, q1]; ring), rfl⟩
    · rw [map_mul, q2, arc.const] at this
      simp only [Expansion.form, Finset.mul_sum] at this ⊢
      refine (Finset.sum_congr rfl fun J _ => ?_).trans (this.trans (by simp [mul_assoc]))
      have : Expansion.mono a (fun i => s * b i) J = s ^ Jᶜ.card * Expansion.mono a b J := by
        simp [Expansion.mono, Finset.prod_ite, Finset.prod_mul_distrib, Finset.filter_not, Finset.compl_eq_univ_sdiff, mul_left_comm]
      rw [this]; ring
    · have m : (C.mark L (w i)).τ ∈ L.toSubgroup := (th.deep i).isTau.1.2
      have : ∀ T, cl L.toSubgroup T ((C.mark L (w i)).τ ^ s) ^ s = cl L.toSubgroup T (C.mark L (w i)).τ := fun T => by
        rw [cl_of_mem m, show cl L.toSubgroup T ((C.mark L (w i)).τ ^ s) = _ from cl_coe (⟨_, m⟩ ^ s), map_zpow]
        rcases y.sign with rfl | rfl <;> simp
      simpa [(y.mark (t i)).2.2.1, tT.eq _ (zpow_mem m s), tS.eq _ (zpow_mem m s), this] using arc.tau i
    · have m := (th.deep i).isFrob.1
      have := y.coeff_zpow (F.toMonoidHom.comp (of _)) (a := cl L.toSubgroup T (C.mark L (w i)).φ) (z := b i) (by simpa [arc.const] using arc.phi i)
      simpa [(y.mark (t i)).2.1, tT.eq _ m, tS.eq _ m, arc.const] using this
  intro J
  have k0 := congrFun key ∅
  have k1 := congrFun key J
  rw [r.A_empty, r'.A_empty, Finset.compl_empty, Finset.card_univ, ← J.card_add_card_compl] at k0
  apply (((z.isUnit.map (System.lower L.toSubgroup C.X.Λ le)).map f).mul hc).mul_left_cancel
  linear_combination (s : C.O) ^ J.card * k1 - C.A L χ' (fun i => g • w i) e J * k0
end Sym

section
open Polynomial hiding C
theorem aeval_ne_zero {A G : Type} [CommRing A] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {a : G} (h : ¬ IsOfFinOrder a)
    {P : A[X]} (h0 : P.coeff 0 ≠ 0) : aeval (of A a) P ≠ 0 := fun e => by
  choose U hU using fun n : ℕ => not_forall.1 fun k : ∀ O : OpenSubgroup G, a ^ (n + 1) ∈ O =>
    h (isOfFinOrder_iff_pow_eq_one.2 ⟨_, n.succ_pos, Setting.Aux.eq_one_of_forall_mem (p := p) k⟩)
  obtain ⟨V, hV⟩ : ∃ V : OpenSubgroup G, ∀ n ∈ Finset.range P.natDegree, (a : G ⧸ V.toSubgroup) ^ (n + 1) ≠ 1 :=
    ⟨(Finset.range P.natDegree).inf U, fun n hn k => hU n (Finset.inf_le (f := U) hn ((QuotientGroup.eq_one_iff (a ^ (n + 1))).1 k))⟩
  have := congrArg (fun x => (proj V x).coeff 1) e
  simp [aeval_eq_sum_range, Finset.sum_range_succ'] at this
  rw [Finset.sum_eq_zero fun n hn => by simp [hV n hn], zero_add] at this
  exact h0 this

end

end Calc
end ArtinSoluble.G
