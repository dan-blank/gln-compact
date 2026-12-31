import Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.InertialType
section

open scoped Matrix TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement TensorProductLifting GaloisComparison IsLocalRing Polynomial

namespace LocalLiftingRing
variable {l : ℕ} [Fact l.Prime] {n : ℕ} {H : Subgroup G} {ρb : Rep n (kl l)} {E : Cf l}

lemma Alg.quot_mem (a : Alg) {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R} (fd : FiniteDimensional ℚ_[l] E)
    {S I} (q : IsQuot H R ρ S I) {r : R.R}
    (h : ∀ x : R.R →ₐ[OE E] Ql l, I ≤ RingHom.ker x → x r = 0) : r ∈ I := by
  by_contra c
  have rad : I.IsRadical := (Ideal.isRadical_iff_quotient_reduced I).2 q.red
  have : (l : R.R) * r ∉ I.radical := fun z => c (q.tf r (rad z))
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf] at this
  push Not at this
  obtain ⟨𝔮, ⟨q1, q2⟩, q3⟩ := this
  obtain ⟨x, x1, x2⟩ := (a.dens l E R fd).1 𝔮 q2 (fun z => q3 (Ideal.mul_mem_right _ _ z)) r
    fun z => q3 (Ideal.mul_mem_left _ _ z)
  exact x2 (h x (q1.trans x1))

lemma Alg.pt_in (a : Alg) {R : CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R} (fd : FiniteDimensional ℚ_[l] E)
    (u : IsUniv E H ρb R ρ) {σ : Rep n (Ol l)} (hσ : σ ∈ Lifts H ρb)
    (e : ∀ g ∈ H, ∀ i j, (gen σ g).val i j ∈ E) :
    ∃ x : R.R →ₐ[OE E] Ql l, IsPt H ρ (x : R.R →+* Ql l) σ ∧ ∀ r, x r ∈ E := by
  obtain ⟨σE, p, h, c⟩ := a.lift_self fd hσ.1 e
  obtain ⟨φ, φ3, -⟩ := u.2 (a.self E fd) σE (lift_of hσ p h c)
  refine ⟨⟨(OE E).subtype.comp (φ : R.R →+* (a.self E fd).R),
    fun o => congrArg Subtype.val (φ.commutes o)⟩, fun g hg => ?_, fun r => (φ r).2.1⟩
  ext i j
  exact (congrArg (fun M => ((M.val i j : OE E) : Ql l)) (φ3 g hg)).trans
    (congrArg (fun M => ((M.val i j : Ol l) : Ql l)) (p g hg))

lemma Alg.loc_dom (a : Alg) {R : CompleteNoetherianLocalAlgebra E} {I : Ideal R.R} (s : FSmooth E (R.R ⧸ I))
    {x : R.R →ₐ[OE E] Ql l} (h : I ≤ RingHom.ker x) (e : ∀ r, x r ∈ E) {r r' : R.R}
    (m : r * r' ∈ I) : ∃ c, x c ≠ 0 ∧ (c * r ∈ I ∨ c * r' ∈ I) := by
  obtain ⟨y, rfl⟩ := desc_pt (Ideal.Quotient.mkₐ _ I) Ideal.Quotient.mk_surjective x
    ((Ideal.mk_ker (I := I)).le.trans h)
  obtain ⟨c, c1, c2⟩ := a.smDom l E _ y s (fun b => by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b; exact e b) (Ideal.Quotient.mk I r)
    (Ideal.Quotient.mk I r') (Ideal.Quotient.eq_zero_iff_mem.2 m)
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  exact ⟨c, c1, c2.imp Ideal.Quotient.eq_zero_iff_mem.1 Ideal.Quotient.eq_zero_iff_mem.1⟩

theorem connEq (a : Alg) (gl : T.GoodLoc) (lg : T.LargeEx) {D : PH} (K : CrystallineQuotientRingExists D) :
    T.ConnEq D := by
  intro n l _ k k' P h ρ ρ' t le fd' c
  have hH := gl l k P Fact.out t.1 t.2.1
  have l' : ρ' ∈ Lifts (loc k P) (red ρ') := ⟨c.rep₂, fun _ _ => rfl⟩
  obtain ⟨E₁, f₁, e₁, o₁⟩ := a.over_lift hH l'
  obtain ⟨E₂, f₂, lE⟩ := lg l k P t.1
  have big : ∀ E : Cf l, E₁ ⊔ E₂ ≤ E → FiniteDimensional ℚ_[l] E → ∃ (R : CompleteNoetherianLocalAlgebra E) (u : Rep n R.R),
      IsUniv E (loc k P) (red ρ') R u ∧ ∃ I, IsQuot (loc k P) R u (D.S k k' P h) I ∧
        FSmooth E (R.R ⧸ I) ∧ ∃ x : R.R →ₐ[OE E] Ql l, IsPt (loc k P) u (x : R.R →+* Ql l) ρ' ∧
        (∀ r, x r ∈ E) ∧ I ≤ RingHom.ker x := fun E e fE => by
    obtain ⟨R, u, hu⟩ := a.univEx l n E _ _ fE hH (o₁.mono (le_sup_left.trans e))
    obtain ⟨I, q, s, -⟩ := K n l k P E _ R u h t.1 t.2.1 t.2.2 fE (lE.mono (le_sup_right.trans e)) hu
      k' le fd'
    obtain ⟨x, x1, x2⟩ := a.pt_in fE hu l' fun g hg i j => (le_sup_left.trans e) (e₁ g hg i j)
    exact ⟨R, u, hu, I, q, s, x, x1, x2, (q.pts x _ x1).2 c.S₂⟩
  have f := fd_sup' f₁ f₂
  obtain ⟨R, u, hu, I, q, s, x', x1, x2, x3⟩ := big _ le_rfl f
  obtain ⟨r1, r2, r3⟩ := regIff a l n _ _ _ R u f hH hu
  refine ⟨fun ρ'' c' => ?_, fun hr hc => ?_⟩
  ·
    have K2 : ∀ f g, Reg (loc k P) (red ρ') f → Reg (loc k P) (red ρ') g →
        (∀ σ ∈ Lifts (loc k P) (red ρ'), D.S k k' P h σ → f σ * g σ = 0) →
        ∃ c, Reg (loc k P) (red ρ') c ∧ c ρ' ≠ 0 ∧
          ((∀ σ ∈ Lifts (loc k P) (red ρ'), D.S k k' P h σ → c σ * f σ = 0) ∨
            ∀ σ ∈ Lifts (loc k P) (red ρ'), D.S k k' P h σ → c σ * g σ = 0) := by
      rintro f g ⟨F₁, g₁, h₁⟩ ⟨F₂, g₂, h₂⟩ e
      have fE := fd_sup' (fd_sup' f₁ f₂) (fd_sup' g₁ g₂)
      obtain ⟨R, u, hu, I, q, s, x', x1, x2, x3⟩ := big _ le_sup_left fE
      obtain ⟨r1, -, r3⟩ := regIff a l n _ _ _ R u fE hH hu
      obtain ⟨b, r, hr⟩ := h₁ _ (le_sup_left.trans le_sup_right) fE R u hu
      obtain ⟨b', r', hr'⟩ := h₂ _ (le_sup_right.trans le_sup_right) fE R u hu
      obtain ⟨c, c1, c2⟩ := a.loc_dom s x3 x2 (r := r) (r' := r') (a.quot_mem fE q fun x hx => by
        obtain ⟨σ, p⟩ := ((a.ptInt l _ R x fE).2.2 n _ _ u hu.1).1
        rw [map_mul, ← hr x σ p, ← hr' x σ p, mul_mul_mul_comm,
          e σ (a.pt_lift fE hu.1 p) ((q.pts x σ p).1 hx), mul_zero])
      obtain ⟨F, F1, F2⟩ := r3 (1 ⊗ₜ c)
      refine ⟨F, F1, by rwa [F2 _ _ x1, bar_tmul, one_mul], c2.imp ?_ ?_⟩ <;> intro z σ p S <;>
        obtain ⟨x, p', -⟩ := r1 σ p <;> have := (q.pts x σ p').2 S z <;>
        rw [RingHom.mem_ker, map_mul] at this <;> rw [F2 _ _ p', bar_tmul, one_mul]
      · rw [← hr x σ p', mul_left_comm] at this
        exact (mul_eq_zero.1 this).resolve_left (l_pow_ne b)
      · rw [← hr' x σ p', mul_left_comm] at this
        exact (mul_eq_zero.1 this).resolve_left (l_pow_ne b')
    let 𝔭 : Ideal (Ql l ⊗[OE (E₁ ⊔ E₂)] R.R) :=
      { carrier := {c | ∃ d, bar x' d ≠ 0 ∧ ∀ x, I ≤ RingHom.ker x → bar x d * bar x c = 0}
        add_mem' := fun {c c'} ⟨d, d1, d2⟩ ⟨d', e1, e2⟩ => ⟨d * d', by simp [d1, e1], fun x p => by
          rw [map_mul, map_add]
          linear_combination bar x d' * d2 x p + bar x d * e2 x p⟩
        zero_mem' := ⟨1, by simp, by simp⟩
        smul_mem' := fun c c' ⟨d, d1, d2⟩ => ⟨d, d1, fun x p => by
          rw [smul_eq_mul, map_mul, mul_left_comm, d2 x p, mul_zero]⟩ }
    have pt := fun x => ((a.ptInt l _ R x f).2.2 n _ _ u hu.1).1
    have pr : 𝔭.IsPrime := ⟨fun z => by
        obtain ⟨d, d1, d2⟩ : (1 : Ql l ⊗[OE (E₁ ⊔ E₂)] R.R) ∈ 𝔭 := z ▸ trivial
        exact d1 (by simpa using d2 x' x3), fun {c c'} ⟨d, d1, d2⟩ => by
      obtain ⟨F, F1, F2⟩ := r3 (d * c)
      obtain ⟨F', F1', F2'⟩ := r3 c'
      obtain ⟨J, J1, J2, J3⟩ := K2 F F' F1 F1' fun σ p S => by
        obtain ⟨x, p', -⟩ := r1 σ p
        rw [F2 _ _ p', F2' _ _ p', map_mul, mul_assoc, ← map_mul]
        exact d2 x ((q.pts x σ p').2 S)
      obtain ⟨j, hj⟩ := r2 J J1
      rw [hj _ _ x1] at J2
      refine J3.imp (fun z => ⟨j * d, by simp [d1, J2], fun x p => ?_⟩) fun z => ⟨j, J2, fun x p => ?_⟩ <;>
        obtain ⟨σ, p'⟩ := pt x <;> have := z σ (a.pt_lift f hu.1 p') ((q.pts x σ p').1 p)
      · rwa [hj _ _ p', F2 _ _ p', map_mul, ← mul_assoc, ← map_mul] at this
      · rwa [hj _ _ p', F2' _ _ p'] at this⟩
    have sub : ∀ σ, Conn (loc k P) (D.S k k' P h) ρ' σ → ∃ x : R.R →ₐ[OE (E₁ ⊔ E₂)] Ql l,
        IsPt (loc k P) u (x : R.R →+* Ql l) σ ∧ 𝔭 ≤ RingHom.ker (bar x) := by
      rintro σ ⟨Z, z1, z2, z3, z4, z5⟩
      obtain ⟨x, p, -⟩ := r1 σ (z1 z5)
      refine ⟨x, p, fun c ⟨d, d1, d2⟩ => ?_⟩
      obtain ⟨F, F1, F2⟩ := r3 d
      obtain ⟨F', F1', F2'⟩ := r3 c
      exact (F2' _ _ p).symm.trans ((z3 F F' F1 F1' fun τ t => by
        obtain ⟨y, p', -⟩ := r1 τ (z1 t)
        rw [F2 _ _ p', F2' _ _ p']
        exact d2 y ((q.pts y τ p').2 (z2 τ t))).resolve_left
          (fun z => d1 ((F2 _ _ x1).symm.trans (z _ z4))) σ z5)
    refine .of (ρb := red ρ') (Z := {σ | ∃ x : R.R →ₐ[OE (E₁ ⊔ E₂)] Ql l,
      IsPt (loc k P) u (x : R.R →+* Ql l) σ ∧ 𝔭 ≤ RingHom.ker (bar x)}) ?_ ?_ (fun f' g hf hg e => ?_)
      (sub _ c.symm) (sub _ c')
    · rintro σ ⟨x, p, -⟩; exact a.pt_lift f hu.1 p
    · rintro σ ⟨x, p, w⟩
      refine (q.pts x σ p).1 fun r hr => ?_
      have : (1 : Ql l) ⊗ₜ r ∈ 𝔭 := ⟨1, by simp, fun y p => by simpa [bar_tmul] using p hr⟩
      simpa [RingHom.mem_ker, bar_tmul] using w this
    · obtain ⟨c, hc⟩ := r2 f' hf
      obtain ⟨d, hd⟩ := r2 g hg
      have : c * d ∈ 𝔭 := by
        by_contra z
        obtain ⟨x, y1, y2⟩ := (a.dens l _ R f).2 _ pr _ z
        obtain ⟨σ, p⟩ := pt x
        exact y2 (by rw [map_mul, ← hc x σ p, ← hd x σ p]; exact e σ ⟨x, p, y1⟩)
      exact (pr.mem_or_mem this).imp
        (fun z σ ⟨x, p, q⟩ => (hc x σ p).trans (q z)) fun z σ ⟨x, p, q⟩ => (hd x σ p).trans (q z)
  · obtain ⟨J, j1, -, j2⟩ := K n l k P _ _ R u h t.1 t.2.1 t.2.2 f (lE.mono le_sup_right) hu
      k le_rfl t.1
    have := RingHom.ker_isPrime x'
    obtain ⟨𝔮, q1, q2⟩ := Ideal.exists_minimalPrimes_le ((j1.pts x' _ x1).2 ⟨c.S₂.1, hc⟩)
    have q3 := j2 hr k' I le fd' q q1
    let M : Ideal R.R :=
      { carrier := {r | ∃ c, x' c ≠ 0 ∧ c * r ∈ I}
        add_mem' := fun {r r'} ⟨c, c1, c2⟩ ⟨d, d1, d2⟩ => ⟨c * d, by simp [c1, d1], by
          rw [show c * d * (r + r') = d * (c * r) + c * (d * r') by ring]
          exact add_mem (I.mul_mem_left _ c2) (I.mul_mem_left _ d2)⟩
        zero_mem' := ⟨1, by simp, by simp⟩
        smul_mem' := fun b r ⟨c, c1, c2⟩ => ⟨c, c1, by
          rw [smul_eq_mul, mul_left_comm]; exact I.mul_mem_left _ c2⟩ }
    have pr : M.IsPrime := ⟨fun z => by
        obtain ⟨c, c1, c2⟩ : (1 : R.R) ∈ M := z ▸ trivial
        exact c1 (by simpa using (x3 c2 : x' _ = 0)), fun {r r'} ⟨c, c1, c2⟩ => by
      obtain ⟨d, d1, d2⟩ := a.loc_dom s x3 x2 (r := c * r) (r' := r') (by rwa [mul_assoc])
      exact d2.imp (fun z => ⟨d * c, by simp [c1, d1], by rwa [mul_assoc]⟩) fun z => ⟨d, d1, z⟩⟩
    have qM : 𝔮 ≤ M := q3.2 ⟨pr, fun r hr => ⟨1, by simp, by simpa⟩⟩ fun r ⟨c, c1, c2⟩ =>
      (q3.1.1.mem_or_mem (q3.1.2 c2)).resolve_left fun z => c1 (q2 z)
    obtain ⟨Z, z1, z2, z3, z4, z5⟩ := c.symm
    obtain ⟨x, p, -⟩ := r1 ρ (z1 z5)
    refine ((j1.pts x ρ p).1 fun r hr => ?_).2
    obtain ⟨c, c1, c2⟩ := qM (q1.1.2 hr)
    obtain ⟨F, F1, F2⟩ := r3 (1 ⊗ₜ c)
    obtain ⟨F', F1', F2'⟩ := r3 (1 ⊗ₜ r)
    have := (z3 F F' F1 F1' fun τ t => by
      obtain ⟨y, p', -⟩ := r1 τ (z1 t)
      rw [F2 _ _ p', F2' _ _ p', bar_tmul, bar_tmul, one_mul, one_mul, ← map_mul]
      exact (q.pts y τ p').2 (z2 τ t) c2).resolve_left
        (fun z => c1 (by simpa [F2 _ _ x1, bar_tmul] using z _ z4)) ρ z5
    simpa [F2' _ _ p, bar_tmul] using this

end LocalLiftingRing
end
section

open scoped Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement TensorProductLifting GaloisComparison IsLocalRing Polynomial

namespace LocalLiftingRing
variable {l : ℕ} [Fact l.Prime] {n : ℕ} {D : PH} {k k' : Fld} {P : Ideal Zb}
  {ρ ρ' ρ'' σ σ' : Rep n (Ol l)}

lemma smul_max (s : G) (hP : P.IsMaximal) : (s • P).IsMaximal :=
  Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb s)

structure LiftingRingHypotheses (D : PH) : Prop where
  a : Alg
  gl : T.GoodLoc
  tm : T.Tm
  L : Laws D
  K : CrystallineQuotientRingExists D
  lg : T.LargeEx
  cu : T.ConnUnr

namespace LiftingRingHypotheses
variable (Q : LiftingRingHypotheses D)
include Q
lemma si : T.SimIff D := simIff Q.a Q.gl Q.lg Q.L Q.K
lemma good (fd : FiniteDimensional ℚ k) (hP : P.IsMaximal) : Good l (loc k P) :=
  Q.gl l k P Fact.out fd hP
lemma move {H H' : Subgroup G} (hH : Good l H) (hH' : Good l H') {S S' : Rep n (Ol l) → Prop}
    (c : Conn H S ρ ρ') (X : GL (Fin n) (Ol l)) (s : G) (hs : ∀ g ∈ H', s⁻¹ * g * s ∈ H)
    (m : ∀ σ σ', IsRep H σ → S σ → (∀ g ∈ H', σ' g = X * σ (s⁻¹ * g * s) * X⁻¹) → S' σ')
    (e : ∀ g ∈ H', σ g = X * ρ (s⁻¹ * g * s) * X⁻¹) (e' : ∀ g ∈ H', σ' g = X * ρ' (s⁻¹ * g * s) * X⁻¹) :
    Conn H' S' σ σ' := (connOps Q.a l n H H' hH hH' S ρ ρ' c).2.1 X s S' σ σ' hs m e e'
lemma S_res (t : At l k P) (t' : At l k' P) (le : loc k' P ≤ loc k P) {k₁ k₂ : Fld} (l₁ : k ≤ k₁)
    (f₂ : FiniteDimensional ℚ k₂) (l₂ : k₁ ≤ k₂) (l₃ : k' ≤ k₂) (f₁ : FiniteDimensional ℚ k₁) {h}
    (r : IsRep (loc k P) σ) (s : D.S k k₁ P h σ) {X : GL (Fin n) (Ol l)}
    (e : ∀ g ∈ loc k' P, σ' g = X * σ g * X⁻¹) : D.S k' k₂ P h σ' :=
  have r' : IsRep (loc k' P) σ' := TensorProductLifting.IsRep.congr (isRep_conjRep₂ (r.mono le) X) e
  have i : Iso (loc k' P) (gen σ) (gen σ') := Iso.gen ⟨X, e⟩
  ⟨(Q.L.res n l k k' P σ σ' t t' le r r' i).2 h s.1, (Q.L.res n l k₁ k₂ P σ σ' ⟨f₁, t.2⟩ ⟨f₂, t.2⟩
    (loc_mono l₂) (r.mono (loc_mono l₁)) (r'.mono (loc_mono l₃)) (i.mono (loc_mono l₃))).1 s.2⟩

theorem res (fd' : FiniteDimensional ℚ k') (le : loc k' P ≤ loc k P) (e : Iso (loc k' P) ρ σ)
    (e' : Iso (loc k' P) ρ' σ') (h : simB D n l k P ρ ρ') : simB D n l k' P σ σ' := by
  obtain ⟨fd, hP, X, h1, h2⟩ := (Q.si n l k P _ _).1 h
  obtain ⟨Y, e⟩ := e
  obtain ⟨Y', e'⟩ := e'
  have z : ∀ g ∈ loc k' P, cj (Y * X * Y'⁻¹) σ' g = Y * cj X ρ' (1⁻¹ * g * 1) * Y⁻¹ := fun g hg => by
    simp only [cj, e' g hg]; group
  refine (Q.si n l k' P _ _).2 ⟨fd', hP, Y * X * Y'⁻¹, fun hl => Q.move (Q.good fd hP) (Q.good fd' hP)
    (h1 hl) Y 1 (fun g hg => by simpa using le hg) (fun _ _ _ _ _ => trivial) (by simpa using e) z, fun hl => ?_⟩
  obtain ⟨h, k₁, l₁, f₁, c⟩ := h2 hl
  exact ⟨h, k₁ ⊔ k', le_sup_right, fd_sup f₁ fd', Q.move (Q.good fd hP) (Q.good fd' hP) c Y 1
    (fun g hg => by simpa using le hg) (fun τ τ' r s e => Q.S_res ⟨fd, hP, hl⟩ ⟨fd', hP, hl⟩ le l₁ (fd_sup f₁ fd')
      le_sup_left le_sup_right f₁ r s (by simpa using e)) (by simpa using e) z⟩

theorem symm (h : simB D n l k P ρ ρ') : simB D n l k P ρ' ρ := by
  obtain ⟨fd, hP, X, h1, h2⟩ := (Q.si n l k P _ _).1 h
  refine Q.res fd le_rfl (iso_conjRep₂ X ρ').symm (.refl _ _) ((Q.si n l k P _ _).2 ⟨fd, hP, 1, ?_⟩)
  rw [conjRep_one₂]
  exact ⟨fun hl => (h1 hl).symm, fun hl => let ⟨h, k', a, b, c⟩ := h2 hl; ⟨h, k', a, b, c.symm⟩⟩

lemma of_conn (t : At l k P) {h k'} (le : k ≤ k') (fd : FiniteDimensional ℚ k')
    (c : Conn (loc k P) (D.S k k' P h) ρ ρ') : simB D n l k P ρ ρ' :=
  (Q.si n l k P _ _).2 ⟨t.1, t.2.1, 1, fun z => (z t.2.2).elim, fun _ => ⟨h, k', le, fd, by
    rwa [conjRep_one₂]⟩⟩
lemma of_conn' (fd : FiniteDimensional ℚ k) (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) {X}
    (c : Conn (loc k P) (fun _ => True) ρ (cj X ρ')) : simB D n l k P ρ ρ' :=
  (Q.si n l k P _ _).2 ⟨fd, hP, X, fun _ => c, fun z => (hl z).elim⟩
theorem refl (t : At l k P) (r : IsRep (loc k P) ρ) (c : D.cris n l k P ρ) : simB D n l k P ρ ρ :=
  let ⟨_, h⟩ := Q.L.ex n l k P ρ t r c; Q.of_conn t le_rfl t.1 (.refl r ⟨h, c⟩)

theorem trans (hl : (l : Zb) ∈ P) (h : simB D n l k P ρ ρ') (h' : simB D n l k P ρ' ρ'') :
    simB D n l k P ρ ρ'' := by
  obtain ⟨fd, hP, X, -, h2⟩ := (Q.si n l k P _ _).1 (Q.symm h)
  obtain ⟨-, -, Y, -, h3⟩ := (Q.si n l k P _ _).1 h'
  obtain ⟨a, k₁, l₁, f₁, c₁⟩ := h2 hl
  obtain ⟨b, k₂, l₂, f₂, c₂⟩ := h3 hl
  have t : At l k P := ⟨fd, hP, hl⟩
  have f := fd_sup f₁ f₂
  have u := (Q.L.uniq n l k P ρ' b a t c₁.rep₁ c₂.S₁.1).1 c₁.S₁.1
  have d₁ := c₁.mono (S' := D.S k (k₁ ⊔ k₂) P a) fun τ r s =>
    Q.S_res (X := 1) t t le_rfl l₁ f le_sup_left (l₁.trans le_sup_left) f₁ r s (by simp)
  have d₂ := c₂.mono (S' := D.S k (k₁ ⊔ k₂) P a) fun τ r s =>
    Q.S_res (X := 1) t t le_rfl l₂ f le_sup_right (l₁.trans le_sup_left) f₂ r
      ⟨(Q.L.uniq n l k P τ b a t r s.1).2 u, s.2⟩ (by simp)
  exact Q.res fd le_rfl (iso_conjRep₂ X ρ).symm (iso_conjRep₂ Y ρ'').symm (Q.of_conn t (l₁.trans le_sup_left) f
    ((connEq Q.a Q.gl Q.lg Q.K n l k _ P a _ _ t (l₁.trans le_sup_left) f d₁.symm).1 _ d₂))

theorem tens (h : simB D n l k P ρ ρ') (h' : simB D n l k P σ σ') :
    simB D (n * n) l k P (tens ρ σ) (tens ρ' σ') := by
  obtain ⟨fd, hP, X, h1, h2⟩ := (Q.si n l k P _ _).1 h
  obtain ⟨-, -, Y, h3, h4⟩ := (Q.si n l k P _ _).1 h'
  have g := Q.good (l := l) fd hP
  refine Q.res fd le_rfl (.refl _ _) (TensorProductLifting.Iso.tens (iso_conjRep₂ X ρ') (iso_conjRep₂ Y σ')).symm ?_
  by_cases hl : (l : Zb) ∈ P
  · obtain ⟨a, k₁, l₁, f₁, c₁⟩ := h2 hl
    obtain ⟨b, k₂, l₂, f₂, c₂⟩ := h4 hl
    have t : At l k P := ⟨fd, hP, hl⟩
    have f := fd_sup f₁ f₂
    have le := l₁.trans (le_sup_left (b := k₂))
    obtain ⟨c, hc⟩ := (Q.L.tens n l k P t).2 a b
    exact Q.of_conn (h := c) t le f ((connOps Q.a l n _ _ g g _ _ _ c₁).2.2.1 _ _ _ _ c₂
      fun u v r r' s s' => ⟨hc u v r r' s.1 s'.1, (Q.L.tens n l _ P ⟨f, t.2⟩).1 u v
        (r.mono (loc_mono le)) (r'.mono (loc_mono le))
        (Q.S_res (X := 1) t t le_rfl l₁ f le_sup_left le f₁ r s (by simp)).2
        (Q.S_res (X := 1) t t le_rfl l₂ f le_sup_right le f₂ r' s' (by simp)).2⟩)
  · refine Q.of_conn' (X := 1) fd hP hl ?_
    rw [conjRep_one₂]
    exact (connOps Q.a l n _ _ g g _ _ _ (h1 hl)).2.2.1 _ _ _ _ (h3 hl) fun _ _ _ _ _ _ => trivial

theorem dg (a b : Fin n → G → (Ol l)ˣ) (fd : FiniteDimensional ℚ k) (hP : P.IsMaximal)
    (ra : IsRep (loc k P) (dg a)) (rb : IsRep (loc k P) (dg b))
    (e : ∀ j, ∀ g ∈ Ine P ⊓ Gal k, a j g = b j g) (e' : ∀ g ∈ loc k P, red (dg a) g = red (dg b) g)
    (c : (l : Zb) ∈ P → D.cris n l k P (dg a)) : simB D n l k P (dg a) (dg b) := by
  have z := (Q.cu l n k P fd hP).2 a b ra rb e e'
  by_cases hl : (l : Zb) ∈ P
  · have t : At l k P := ⟨fd, hP, hl⟩
    obtain ⟨h, hh⟩ := Q.L.ex n l k P _ t ra (c hl)
    refine Q.of_conn (h := h) t le_rfl fd (z.mono ?_)
    rintro _ r ⟨u, rfl, x⟩
    have := Q.L.ine n l k P u a t r ra x (c hl)
    exact ⟨this.2 h hh, this.1⟩
  · exact Q.of_conn' (X := 1) fd hP hl (by rw [conjRep_one₂]; exact z.mono fun _ _ _ => trivial)

omit Q in
lemma lift_gl (X : GL (Fin n) (kl l)) :
    ∃ Y : GL (Fin n) (Ol l), Matrix.GeneralLinearGroup.map (residue (Ol l)) Y = X := by
  choose s hs using residue_surjective (R := Ol l)
  have e : (residue (Ol l)).mapMatrix (X.val.map s) = X.val := by ext i j; simp [hs]
  obtain ⟨Y, hY⟩ : IsUnit (X.val.map s) := (Matrix.isUnit_iff_isUnit_det _).2 (by
    rw [← residue_ne_zero_iff_isUnit, RingHom.map_det, e]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 X.isUnit).ne_zero)
  exact ⟨Y, Units.ext (by rw [← e, ← hY]; rfl)⟩

theorem unr (fd : FiniteDimensional ℚ k) (hP : P.IsMaximal) (hl : (l : Zb) ∉ P)
    (r : IsRep (loc k P) ρ) (r' : IsRep (loc k P) ρ') (e : Iso (loc k P) (red ρ) (red ρ'))
    (u : Unram k P (gen ρ)) (u' : Unram k P (gen ρ')) : simB D n l k P ρ ρ' := by
  obtain ⟨X, e⟩ := e.symm
  obtain ⟨Y, rfl⟩ := lift_gl X
  exact Q.of_conn' (X := Y) fd hP hl ((Q.cu l n k P fd hP).1 _ _ r (isRep_conjRep₂ r' Y)
    (fun g hg => by rw [e g hg]; simp [red, cj]) u fun g hg =>
      (iso_conjRep₂ (H := loc k P) Y ρ').gen.one (mem_loc_of_mem_inertia_inf_gal hg) (u' g hg))

theorem connects_transport_of_structure (s : G) (fd' : FiniteDimensional ℚ k') (hs : ∀ g ∈ loc k' (s • P), s⁻¹ * g * s ∈ loc k P)
    (h : simB D n l k P ρ ρ') :
    simB D n l k' (s • P) (fun g => ρ (s⁻¹ * g * s)) fun g => ρ' (s⁻¹ * g * s) := by
  obtain ⟨fd, hP, X, h1, h2⟩ := (Q.si n l k P _ _).1 h
  have hP' := smul_max s hP
  have sm : Same ⊥ P (s • P) := ⟨s, Gal_bot s, rfl⟩
  refine (Q.si n l k' _ _ _).2 ⟨fd', hP', X, fun hl => Q.move (Q.good fd hP) (Q.good fd' hP')
    (h1 fun z => hl (sm.nat z)) 1 s hs (fun _ _ _ _ _ => trivial) (by simp) (by simp [cj]), fun hl => ?_⟩
  have hl₀ := sm.symm.nat hl
  obtain ⟨h, k₁, l₁, f₁, c⟩ := h2 hl₀
  have := fd_sup f₁ fd'
  obtain ⟨N, f, le, nN⟩ := exists_normal (k₁ ⊔ k')
  obtain ⟨h', -, hh⟩ := (Q.L.move n l k k' P s ⟨fd, hP, hl₀⟩ ⟨fd', hP', hl⟩ hs).2 h
  refine ⟨h', N, le_sup_right.trans le, f, Q.move (Q.good fd hP) (Q.good fd' hP') c 1 s hs
    (fun τ τ' r t e => Q.S_res (X := 1) ⟨fd', hP', hl⟩ ⟨fd', hP', hl⟩ le_rfl (le_sup_right.trans le) f
      le_rfl (le_sup_right.trans le) f (by simpa [conjRep_one₂] using isRep_move r 1 hs) ⟨hh τ r t.1,
        (Q.L.move n l k₁ N P s ⟨f₁, hP, hl₀⟩ ⟨f, hP', hl⟩ fun g hg => ⟨mem_Dec_smul.1 hg.1,
          Gal_anti (le_sup_left.trans le) (by simpa using nN s⁻¹ g hg.2)⟩).1 τ
          (r.mono (loc_mono l₁)) t.2⟩ e) (by simp) (by simp [cj])⟩

theorem dual {c : ℕ} {θ : G → (Ol l)ˣ} (hθ : ∀ g, eps l g ^ c * ((θ g : Ol l) : Ql l) = 1)
    (rθ : IsRep (loc k P) (TensorProductLifting.dg (n := n) fun _ => θ)) (h : simB D n l k P ρ ρ') :
    simB D n l k P (tw (dual ρ) θ) (tw (dual ρ') θ) := by
  obtain ⟨fd, hP, X, h1, h2⟩ := (Q.si n l k P _ _).1 h
  have g := Q.good (l := l) fd hP
  refine Q.res fd le_rfl (.refl _ _) (σ' := tw (LocalLiftingRing.dual ρ') θ) (ρ' := tw (LocalLiftingRing.dual (cj X ρ')) θ)
    ⟨LocalLiftingRing.dual (fun _ => X⁻¹) 1, fun g _ => Units.ext ?_⟩ ?_
  · have : ∀ M, (TensorProductLifting.dg (n := n) (fun _ => θ) g).val * M = (θ g : Ol l) • M := fun M => by
      ext i j; simp [diagonalCharacters_val₂]
    simp [tw, LocalLiftingRing.dual, cj, this, ← Matrix.transpose_mul, mul_assoc]
  by_cases hl : (l : Zb) ∈ P
  · obtain ⟨a, k₁, l₁, f₁, d⟩ := h2 hl
    obtain ⟨b, -, hb⟩ := (Q.L.dual n l k P c θ ⟨fd, hP, hl⟩ hθ).2 a
    exact Q.of_conn (h := b) ⟨fd, hP, hl⟩ l₁ f₁ ((connOps Q.a l n _ _ g g _ _ _ d).2.2.2 θ _ rθ
      fun u r s => ⟨hb u r s.1, (Q.L.dual n l k₁ P c θ ⟨f₁, hP, hl⟩ hθ).1 u (r.mono (loc_mono l₁)) s.2⟩)
  · refine Q.of_conn' (X := 1) fd hP hl ?_
    rw [conjRep_one₂]
    exact (connOps Q.a l n _ _ g g _ _ _ (h1 hl)).2.2.2 θ _ rθ fun _ _ _ => trivial

end LiftingRingHypotheses
end LocalLiftingRing
end
section

open scoped Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement TensorProductLifting GaloisComparison IsLocalRing Polynomial
open AutomorphyLiftingStatement.World (Adm)

namespace LocalLiftingRing
variable {l : ℕ} [Fact l.Prime] {n : ℕ} {D : PH} {k k' : Fld} {P : Ideal Zb} {H : Subgroup G}
  {ρ ρ' ρ'' σ σ' : Rep n (Ol l)}

lemma isRep_iso (r : IsRep H ρ) (e : Iso H (gen ρ) (gen ρ')) : IsRep H ρ' := by
  obtain ⟨X, e⟩ := e
  refine ⟨fun a ha b hb => gen_inj ?_, ContinuousOn.congr
    (f := fun g => X.val * (gen ρ g).val * X⁻¹.val) ((continuousOn_const.mul r.2).mul
      continuousOn_const) fun g hg => by simp only [e g hg, Units.val_mul]⟩
  rw [map_mul]
  change gen ρ' _ = gen ρ' _ * gen ρ' _
  rw [e a ha, e b hb, e _ (mul_mem ha hb), r.1.gen a ha b hb]; group

lemma exists_theta (c : ℕ) : ∃ θ : G → (Ol l)ˣ, (∀ g, eps l g ^ c * ((θ g : Ol l) : Ql l) = 1) ∧
    ∀ (n : ℕ) (H : Subgroup G), IsRep H (dg (n := n) fun _ => θ) := by
  have n1 : ∀ g, ‖eps l g‖ = 1 := fun g => by
    rw [eps, norm_algebraMap']; exact PadicInt.norm_units _
  have e0 := fun g => pow_ne_zero c (eps_ne (l := l) g)
  refine ⟨fun g => ⟨⟨(eps l g ^ c)⁻¹, mem_padicClosureIntegers_iff_norm_le_one₂.2 (by simp [n1])⟩, ⟨eps l g ^ c, mem_padicClosureIntegers_iff_norm_le_one₂.2 (by simp [n1])⟩,
    Subtype.ext (inv_mul_cancel₀ (e0 g)), Subtype.ext (mul_inv_cancel₀ (e0 g))⟩,
    fun g => mul_inv_cancel₀ (e0 g), fun n H => isRep_diagonalCharacters_iff.2 fun _ => ⟨fun a _ b _ =>
      Units.ext (Subtype.ext (by
        change (eps l (a * b) ^ c)⁻¹ = (eps l a ^ c)⁻¹ * (eps l b ^ c)⁻¹
        rw [eps_mul, mul_pow, mul_inv])), ?_⟩⟩
  refine (Continuous.inv₀ (Continuous.pow ?_ c) e0).continuousOn
  have h := Units.continuous_val.comp (cyclotomicCharacter.continuous l ℚ Qb)
  exact (continuous_algebraMap ℚ_[l] (Ql l)).comp (continuous_subtype_val.comp h)

lemma twist_dual_diagonalRep {A : Type} [CommRing A] (χ : Fin n → G → Aˣ) (θ : G → Aˣ) :
    tw (dual (dg χ)) θ = dg fun j g => θ g * (χ j g)⁻¹ := by
  funext g; ext1
  change Matrix.diagonal _ * (Matrix.diagonal _)ᵀ = Matrix.diagonal _
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]; rfl

namespace LiftingRingHypotheses
variable (Q : LiftingRingHypotheses D)
include Q

theorem dgl_transport_data {N : Fld} (t : At l N P) (nN : IsGaloisOverRat₂ N) (g : G) {θ : G → (Ol l)ˣ} {c : ℕ}
    (θ1 : ∀ g, eps l g ^ c * ((θ g : Ol l) : Ql l) = 1)
    (θ2 : ∀ (n : ℕ) (H : Subgroup G), IsRep H (TensorProductLifting.dg (n := n) fun _ => θ))
    (d : ∃ χ : Fin n → G → (Ol l)ˣ, IsRep (loc N P) (TensorProductLifting.dg χ) ∧ D.cris n l N P (TensorProductLifting.dg χ) ∧
      simB D n l N P ρ (TensorProductLifting.dg χ)) :
    (∃ χ : Fin n → G → (Ol l)ˣ, IsRep (loc N (g • P)) (TensorProductLifting.dg χ) ∧ D.cris n l N (g • P) (TensorProductLifting.dg χ) ∧
      simB D n l N (g • P) (fun x => ρ (g⁻¹ * x * g)) (TensorProductLifting.dg χ)) ∧
    ∃ χ : Fin n → G → (Ol l)ˣ, IsRep (loc N (g • P)) (TensorProductLifting.dg χ) ∧ D.cris n l N (g • P) (TensorProductLifting.dg χ) ∧
      simB D n l N (g • P) (tw (LocalLiftingRing.dual fun x => ρ (g⁻¹ * x * g)) θ) (TensorProductLifting.dg χ) := by
  obtain ⟨χ, r, c, s⟩ := d
  have hs : ∀ x ∈ loc N (g • P), g⁻¹ * x * g ∈ loc N P :=
    fun x hx => ⟨mem_Dec_smul.1 hx.1, by simpa using nN g⁻¹ x hx.2⟩
  have s' := Q.connects_transport_of_structure g t.1 hs s
  have t' : At l N (g • P) := ⟨t.1, s'.2.1, Same.nat (k := ⊥) ⟨g, Gal_bot g, rfl⟩ t.2.2⟩
  have c' := (Q.L.move n l N N P g t t' hs).1 _ r c
  have s'' := Q.dual θ1 (θ2 _ _) s'
  have c'' := (Q.L.dual n l N _ _ θ t' θ1).1 _ s'.2.2.2.1 c'
  refine ⟨⟨fun j x => χ j (g⁻¹ * x * g), s'.2.2.2.1, c', s'⟩,
    fun j x => θ x * (χ j (g⁻¹ * x * g))⁻¹, ?_⟩
  rw [← twist_dual_diagonalRep (fun j x => χ j (g⁻¹ * x * g)) θ]
  exact ⟨s''.2.2.2.1, c'', s''⟩

lemma dgl_of_le (t : At l k P) (fd : FiniteDimensional ℚ k') (le : k ≤ k') (r : IsRep (loc k P) ρ)
    (d : IsDiagonalizableLift D k P ρ) : IsDiagonalizableLift D k' P ρ := by
  obtain ⟨c, χ, x, y, z⟩ := d
  have m : loc k' P ≤ loc k P := loc_mono le
  exact ⟨(Q.L.res n l k k' P _ _ t ⟨fd, t.2⟩ m r (r.mono m) (.refl _ _)).1 c, χ, x.mono m,
    (Q.L.res n l k k' P _ _ t ⟨fd, t.2⟩ m x (x.mono m) (.refl _ _)).1 y,
    Q.res fd m (.refl _ _) (.refl _ _) z⟩

end LiftingRingHypotheses
end LocalLiftingRing
end
