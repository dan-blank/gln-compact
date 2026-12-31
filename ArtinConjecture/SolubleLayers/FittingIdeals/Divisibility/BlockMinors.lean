import ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.Specialisation
import ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.LayerDensity
import ArtinConjecture.SolubleLayers.FittingIdeals.Layers.Main
import ArtinConjecture.SolubleLayers.FittingIdeals.Lagrangian.ModulesOfGraphs
namespace ArtinSoluble.R.Divides
open Setting Iwasawa Charts Bundle IsLocalRing

theorem pair_eq_zero {R P G E : Type} [CommRing R] [Group G] [AddCommGroup E] [Module R E] {u : R}
    {W : Bundle u P G} {B N Q T m} (h : W.SplitOn B N Q T) (hE : Lives u m T E) {x : Q ⊕ Q → G →₀ R}
    (hx : ∀ w ∈ W.lat Q m, IsFn N (Q.disjSum Q) w →
      u ^ m ∣ ∑ i : Q ⊕ Q, Finsupp.linearCombination R (w (Sum.map (↑) (↑) i)) (x i))
    {v : P ⊕ P → G → E} (hv : W.Mem N Q v) :
    ∑ i : Q ⊕ Q, Finsupp.linearCombination R (v (Sum.map (↑) (↑) i)) (x i) = 0 := by
  have := h.finiteIndex
  let _ := Fintype.ofFinite (G ⧸ N)
  obtain ⟨t, ht, π, hπ⟩ := h.out m
  obtain ⟨l, hl⟩ : ∃ l : (P ⊕ P → G → E) →ₗ[R] E,
      ∀ v, l v = ∑ i : Q ⊕ Q, Finsupp.linearCombination R (v (Sum.map (↑) (↑) i)) (x i) :=
    ⟨∑ i, ∑ g ∈ (x i).support, x i g • (LinearMap.proj (φ := fun _ => E) g).comp
      (LinearMap.proj (φ := fun _ : P ⊕ P => G → E) (i.map (↑) (↑))), fun w => by
        simp [Finsupp.linearCombination_apply, Finsupp.sum]⟩
  apply (hE.bij t ht).1
  simp only [← hl, smul_zero]
  rw [← map_smul, ← hπ.op_eq hE.kill hv, op_apply, map_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  obtain ⟨c, hc⟩ := hx _ (hπ.mem (delta R a)) (hπ.isFn _)
  rw [← hE.kill (c • v a.1 a.2.out), ← mul_smul, ← hc, hl]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_smul, tens_apply, smul_assoc]

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {S : Set (Place p)} [IsFiniteZpModule p (Cl D.K.toSubgroup S)]
  {L : D.Layer} {Q : Finset D.Probe} {t b : Bool} {U : OpenSubgroup (Cl D.K.toSubgroup S)}
  {R O : Type} [CommRing R] [CommRing O]

theorem eta_eq_one (hU : ∀ g : D.GK, ↑g ∈ L.U → toCl _ S g ∈ U) {g : D.GK} (hg : ↑g ∈ L.U) : eta O b U g = 1 := by
  rw [eta_apply, levelChar_eq_one U (hU g hg)]
  cases b <;> simp [(D.mem_Kω.1 (L.le_Kω hg)).2]

theorem eta_congr (hU : ∀ g : D.GK, ↑g ∈ L.U → toCl _ S g ∈ U) {g h : D.GK} (e : L.toGal g = L.toGal h) :
    eta O b U g = eta O b U h := by
  rw [← mul_inv_cancel_left g h, map_mul, eta_eq_one hU (g := g⁻¹ * h) (L.toGal_eq.1 e), mul_one]

def ofRows (x : Q → Q ⊕ Q → L.Gal → O) : Matrix Q (L.Places Q ⊕ L.Places Q) O :=
  .of fun k => Sum.elim (fun z => x k (.inl z.1) z.2) fun z => x k (.inr z.1) z.2

variable (L) in
noncomputable def atLayer [Algebra R O] (c : O) (x : Q → Q ⊕ Q → D.GK →₀ R) :=
  ofRows fun k i g => c * algebraMap R O ((x k i).mapDomain L.toGal g)

variable (S b) in
theorem exists_measure [Algebra R O] (c : O) (x : Q → Q ⊕ Q → D.GK →₀ R) (I : Finset Q) :
    ∃ z : Iwasawa O (Cl D.K.toSubgroup S), ∀ (L : D.Layer) (U : OpenSubgroup (Cl D.K.toSubgroup S)),
      (∀ g : D.GK, ↑g ∈ L.U → toCl _ S g ∈ U) → proj U z = minor b U (atLayer L c x) I := by
  have key : ∀ x : D.GK →₀ R, ∃ z : Iwasawa O (Cl D.K.toSubgroup S), ∀ (L : D.Layer)
      (U : OpenSubgroup (Cl D.K.toSubgroup S)), (∀ g : D.GK, ↑g ∈ L.U → toCl _ S g ∈ U) →
      proj U z = ∑ g, algebraMap O _ (c * algebraMap R O (x.mapDomain L.toGal g)) * eta O b U (L.lift g) := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add x y hx hy =>
      obtain ⟨z, hz⟩ := hx
      obtain ⟨w, hw⟩ := hy
      exact ⟨z + w, fun L U h => by
        simp only [map_add, hz L U h, hw L U h, Finsupp.mapDomain_add, Finsupp.add_apply, mul_add, add_mul,
          Finset.sum_add_distrib]⟩
    | single g a =>
      refine ⟨algebraMap O _ (c * algebraMap R O a) * (of O (toCl _ S g) * (D.branch (Iwasawa O (Cl D.K.toSubgroup S)) b g).1),
        fun L U h => ?_⟩
      rw [Finsupp.mapDomain_single, Finset.sum_eq_single_of_mem (L.toGal g) (Finset.mem_univ _)
        (fun g' _ hg => by simp [hg.symm]), Finsupp.single_eq_same, eta_congr h (L.toGal_lift _),
        map_mul (proj U), AlgHom.commutes, map_mul (proj U), eta_apply, ← D.map_branch (proj (A := O) U).toRingHom]
      rfl
  choose z hz using key
  refine ⟨complementaryMinor (.of fun k i => z (x k i)) (sel I), fun L U h => (map_complementaryMinor (proj U).toRingHom _ _).trans ?_⟩
  rw [minor]
  congr 1
  funext k i
  cases i <;> exact hz _ L U h

variable {X : Slice D} [X.Principal]

variable (X t b Q) in
def IsFraction (hS : pPlaces p ⊆ S) (I : Finset Q) (d e : Iwasawa X.Λ (Cl D.K.toSubgroup S)) : Prop :=
  ∀ (B : Type) [CommRing B] (f : Iwasawa X.Λ (Cl D.K.toSubgroup S) →+* B),
    (∀ r, mapCoeff _ (Ideal.Quotient.mk X.𝔓) (Iwasawa.push X.Λ (D.clToΓ hS) r) ≠ 0 → IsUnit (f r)) →
    ∃ K, (X.sys t b).IsKurihara S (fun q : Q => q.1.toMarked) f K ∧ f d = f e * K I

theorem exists_artinian {A B : Type} [CommRing A] [CommRing B] [IsDomain B] (r : Reduction A B) (hp : r.u ∣ p)
    {m : ℕ} (hm : 0 < m) :
    ∃ (O : Type) (_ : CommRing O) (_ : Algebra A O) (_ : IsArtinianRing O) (_ : IsLocalRing O) (_ : PComplete p O)
      (φ : r.O ⊥ →+* O), Function.Surjective φ ∧ (∀ a, φ (algebraMap A _ a) = algebraMap A O a) ∧
      ∀ z, φ z = 0 ↔ r.uO ⊥ ^ m ∣ z := by
  have : Nontrivial (r.O ⊥ ⧸ Ideal.span {r.uO ⊥ ^ m}) := Ideal.Quotient.nontrivial_iff.2
    (Ideal.span_singleton_ne_top (Ideal.pow_mem_of_mem _ (r.uO_mem_maximalIdeal ⊥) m hm))
  refine ⟨r.O ⊥ ⧸ Ideal.span {r.uO ⊥ ^ m}, inferInstance, inferInstance, ?_,
    .of_surjective' _ Ideal.Quotient.mk_surjective, .of_isNilpotent ⟨m, ?_⟩, Ideal.Quotient.mk _,
    Ideal.Quotient.mk_surjective, fun _ => rfl, Ideal.Quotient.eq_zero_iff_dvd _⟩
  · exact isArtinian_of_tower (r.O ⊥) (isFiniteLength_iff_isNoetherian_isArtinian.1
      (isFiniteLength_quotient_span_singleton _ (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ (r.localCompletion_uO_ne_zero ⊥))))).2
  · exact (Ideal.Quotient.eq_zero_iff_dvd _ ((p : r.O ⊥) ^ m)).2
      (pow_dvd_pow_of_dvd (by simpa using map_dvd (algebraMap A (r.O ⊥)) hp) m)

variable {C : X.Graphs} (hlam : C.M.lam = 1) (hS : D.IsLarge S) (hc : D.CStable S) (ch : C.mods.Charted ⊤ Q ⊥)
  (hcl : ∀ q ∈ Q, toCl _ S q.φK = 1) {I : Finset Q} {d e : Iwasawa X.Λ (Cl D.K.toSubgroup S)}
  (hd : IsFraction Q t b X hS.pPlaces_subset I d e) (hL : Inside S L) (hU : ∀ g : D.GK, ↑g ∈ L.U → toCl _ S g ∈ U)
  {m : ℕ} [Fintype (D.GK ⧸ L.sub)] {x : Q → Q ⊕ Q → D.GK ⧸ L.sub → Iwasawa X.Λ D.Γ}
  (hx : ∀ k, Annihilates (C.mods.W (some t)) L.sub Q m (x k))

theorem pComplete_O {A B : Type} [CommRing A] [CommRing B] (r : Reduction A B) (y) (hp : r.u ∣ p) :
    PComplete p (r.O y) :=
  ⟨CA.isAdicComplete_of_le (I := Ideal.span {r.uO y}) (Ideal.span_singleton_le_span_singleton.2 (by
    simpa using map_dvd (algebraMap A (r.O y)) hp)) (Submodule.fg_span_singleton _)⟩

include hlam hc ch hcl hd hL hU hx

end ArtinSoluble.R.Divides
