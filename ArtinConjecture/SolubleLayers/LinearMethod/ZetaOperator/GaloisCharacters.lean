import ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.GaloisCentralCharacter
import ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.CohomologyClasses
import ArtinConjecture.SolubleLayers.ZetaCocycles.PartialLFunctionProducts
import ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ArtinMap
import ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Existence
import ArtinConjecture.SolubleLayers.LinearMethod.Families.Values.Defs
import ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.AlgebraicCharacters
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂ Under auxiliaryObject₂)
open Z.K (cob)
open C.Rec (Pole M)
open Loc
open Fam (Source Coef)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {𝔰 : Source B} {K : IntermediateField ℚ Qb} [NumberField K] {f : Z.Form} {W : Basic}

theorem eulerAt_eq (h : f.G = K.fixingSubgroup) {v w} (u : Under K v w) : eulerAt K f w = f.euler (f.pl v) := by
  obtain ⟨v', a, e⟩ := Classical.epsilon_spec (p := fun H => ∃ v, Under K v w ∧ H = f.euler (f.pl v)) ⟨_, v, u, rfl⟩
  obtain ⟨g, m, k⟩ := CentralCharacterReciprocity.exists_smul a u
  exact e.trans (congrArg f.euler ((C.Zeta.place_eq_iff_exists_smul (F := f.K)).2 ⟨g, h.ge m, k⟩))

variable (𝔰) in
theorem source_j (x) : 𝔰.Q.j (Qb.toC x) = B.j x := UniformSpace.Completion.coe_injective _ ((RingHom.congr_fun 𝔰.ι_eq (Qb.toC x)).trans (B.coe_j x).symm)

theorem mem_tame {v w} (u : Under K v w) : w ∈ tame p K ↔ v.char ≠ p := CentralCharacterReciprocity.mem_tame u

theorem finite_pls_of_isFinitePlaceSet {T} (h : Z.IsFinitePlaceSet K.fixingSubgroup T) : (auxiliaryObject₂ K T).Finite := CentralCharacterReciprocity.placeSet_eq_image_place (K := K) T ▸ C.Zeta.ArtinReciprocity.finite_place_image_of_finite_char K h.2

theorem above_pls_inter_tame {T} (h : Fam.IsLev p K.fixingSubgroup T) : above p (auxiliaryObject₂ K T ∩ tame p K) = T := Set.ext fun v =>
  ⟨(·.elim (h.2 v) fun ⟨_, ⟨⟨_, m, a⟩, _⟩, b⟩ => let ⟨g, k, e⟩ := CentralCharacterReciprocity.exists_smul a b; e ▸ h.1.1 g k _ m),
    fun m => (em _).imp_right fun n => ⟨C.Zeta.pl K v, ⟨⟨v, m, rfl⟩, (mem_tame (CentralCharacterReciprocity.under_iff.2 rfl)).2 n⟩, rfl⟩⟩

theorem exists_aux {T} (h : Fam.IsLev p K.fixingSubgroup T) {q q' : QPlace} (hq : q.char ≠ p) (hq' : q' ∉ T) (ne : q.char ≠ q'.char) :
    ∃ A : Aux p K, above p A.S = T ∪ Z.primeOf K.fixingSubgroup q ∧ Under K q' A.q' := by
  have l : Fam.IsLev p K.fixingSubgroup (T ∪ Z.primeOf K.fixingSubgroup q) :=
    ⟨⟨fun g m v => Or.imp (h.1.1 g m v) fun ⟨a, k, e⟩ => ⟨g * a, mul_mem m k, by rw [mul_smul, e]⟩, (h.1.2.insert q.char).subset <| by
      rintro _ ⟨v, m | ⟨g, -, rfl⟩, rfl⟩; exacts [.inr ⟨v, m, rfl⟩, .inl (by simp [QPlace.char_smul])]⟩, fun v e => .inl (h.2 v e)⟩
  have u v : Under K v (C.Zeta.pl K v) := rfl
  refine ⟨⟨_, (finite_pls_of_isFinitePlaceSet l.1).inter_of_left _, Set.inter_subset_right, C.Zeta.pl K q', fun m => ?_,
    ⟨q'.char, _, dvd_rfl, fun d => hq' (h.2 _ ((Nat.prime_dvd_prime_iff_eq Fact.out q'.char_prime).1 d).symm)⟩, (CentralCharacterReciprocity.mem_char (u _) q'.char_prime).2 rfl,
    _, ⟨⟨q, .inr ⟨1, one_mem _, one_smul _ _⟩, u q⟩, (mem_tame (u q)).2 hq⟩, mt (CentralCharacterReciprocity.mem_char (u q) q'.char_prime).1 ne⟩, above_pls_inter_tame l, u _⟩
  obtain k | ⟨g, -, rfl⟩ := (above_pls_inter_tame l).le (.inr ⟨_, m, u q'⟩)
  exacts [hq' k, ne (by simp [QPlace.char_smul])]

theorem hasWts_of_isBasic (hW : 0 < W.κ) (hf : Fam.IsBasic B W f) (hG : f.G = K.fixingSubgroup) : ArtinGalois.Z.HasWeights₂ f K fun _ => (𝔰.𝒱 W).wt := 
  ⟨hG, hf.rank, fun g => by
    rw [hf.wt, show (𝔰.𝒱 W).wt = W.wt ∘ Fin.rev from funext (𝔰.basic W hW), ← Finset.image_image, Finset.image_univ_of_surjective Fin.rev_surjective]; rfl⟩

variable [Algebra B.F₀ K] [IsScalarTower B.F₀ K Qb] {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p}
  [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {X : Frame 𝔰.Q K 𝒦} {g : P → GQ} {χ : GQ → ℂ_[p]} {k : GQ → ℤ} {s : Bool}

def Frame.Along (X : Frame 𝔰.Q K 𝒦) (g : P → GQ) : Prop := ∀ v (x : K), (X.π v (algebraMap K _ x) : PadicAlgCl p) = B.j (g v x)

variable (𝔰) in
theorem exists_along (side : ∀ v, g v ∈ B.F₀.fixingSubgroup) (grp : ∀ v s, Fam.decompositionEmbedding₂ B (g v) s ∈ K.fixingSubgroup ↔ s ∈ (𝒦 v).fixingSubgroup)
    (rep : ∀ x : GQ, ∃! v, ∃ s, ∃ h ∈ K.fixingSubgroup, x = toAbsoluteGalois p (B.dec₀ s) * g v * h) : ∃ X : Frame 𝔰.Q K 𝒦, X.Along g := by
  have J (g : GQ) s x : B.j (g (Fam.decompositionEmbedding₂ B g s x)) = _ := CentralCharacterReciprocity.j_dec B g s x
  let G v : K →+* 𝒦 v := (B.j.comp ((g v).toRingHom.comp K.val.toRingHom)).codRestrict _ fun x => ClassFieldTheory₃.mem_of_fix fun s h =>
    (J _ _ _).symm.trans (congrArg (B.j <| g v ·) ((grp v s).2 h x))
  have hG v (s : PadicAbsoluteGaloisGroup₂ p) (x : K) : (s.toAlgHom.comp (𝒦 v).val).toRingHom.comp (G v) x = B.j ((toAbsoluteGalois p (B.dec₀ s) * g v) x) :=
    (J _ _ _).symm.trans (by simp [Fam.decompositionEmbedding₂])
  refine (exists_frame (Q := 𝔰.Q) G (fun v x => ?_) ⟨fun ⟨v, σ⟩ ⟨u, τ⟩ e => ?_, fun σ => ?_⟩).imp fun X h v x => congrArg Subtype.val (h v x)
  · rw [𝔰.σ_eq, source_j]
    exact congrArg B.j ((congrArg (g v) (IsScalarTower.algebraMap_apply _ K Qb x).symm).trans (side v x))
  · obtain ⟨s, rfl⟩ := CentralCharacterReciprocity.exists_galois_extending_embedding σ
    obtain ⟨t, rfl⟩ := CentralCharacterReciprocity.exists_galois_extending_embedding τ
    have m : (toAbsoluteGalois p (B.dec₀ s) * g v)⁻¹ * (toAbsoluteGalois p (B.dec₀ t) * g u) ∈ K.fixingSubgroup := fun x => by
      rw [mul_smul, inv_smul_eq_iff]; exact B.j.injective ((hG u t x).symm.trans ((congrArg (· x) e).symm.trans (hG v s x)))
    obtain rfl : v = u := (rep (toAbsoluteGalois p (B.dec₀ t) * g u)).unique ⟨s, _, m, by group⟩ ⟨t, 1, one_mem _, by group⟩
    exact congrArg _ (AlgHom.ext fun x => (s.symm_apply_eq.1 ((grp v (s⁻¹ * t)).1 (by
      simpa only [Fam.decompositionEmbedding₂, map_mul, map_inv, _root_.mul_inv_rev, mul_assoc] using m) x)).symm)
  · obtain ⟨a, ha⟩ := CentralCharacterReciprocity.exists_aut K B.j σ (Subsingleton.elim ..)
    obtain ⟨v, ⟨s, h, m, rfl⟩, -⟩ := rep a
    exact ⟨⟨v, s.toAlgHom.comp (𝒦 v).val⟩, RingHom.ext fun x => (hG v s x).trans (by rw [ha, AlgEquiv.mul_apply _ h, show h x = x from m x])⟩

theorem Frame.Along.idelic_inc (hX : X.Along g) {A : Type} [CommMonoid A] [TopologicalSpace A] [T2Space A] {χ : GQ → A}
    (h : Z.IsChar K.fixingSubgroup .univ χ) (v u) : (idelic K χ (X.inc v u) : A) = χ (Fam.decompositionEmbedding₂ B (g v) (art (𝒦 v) u)) := by
  have := X.totallyComplex
  rw [X.inc_eq]
  exact (idelic_spec h).1.loc p B (g v) _ _ _ (X.homeo v) (fun x => by rw [← hX, X.π_eq]; rfl) u

theorem Frame.Along.wt_eq (hX : X.Along g) (h : Fam.HasWt B K.fixingSubgroup χ k) {v σ} {a : GQ} (e : ∀ x, X.emb ⟨v, σ⟩ x = Qb.toC (a x)) :
    wt ((idelic K χ).comp (X.inc v)) σ = k a ∧ B.side (ofAbsGaloisRat p a) = side σ := by
  constructor
  · obtain ⟨s, rfl⟩ := CentralCharacterReciprocity.exists_galois_extending_embedding σ
    have J s x : B.j (g v (B.toZ.loc (g v) s x)) = s (B.j (g v x)) := by rw [CentralCharacterReciprocity.loc_eq, CentralCharacterReciprocity.j_dec]
    have m (s : (𝒦 v).fixingSubgroup) : B.toZ.locHom (g v) s ∈ K.fixingSubgroup := fun (x : K) =>
      (g v).injective (B.j.injective ((J _ _).trans (by rw [← hX]; exact s.2 _)))
    let φ : (𝒦 v).fixingSubgroup →* ℂ_[p] := ⟨⟨fun s => χ (B.toZ.locHom (g v) s), (congrArg χ (map_one _)).trans h.isChar.one⟩,
      fun a b => (congrArg χ (map_mul _ a.1 b.1)).trans (h.isChar.mul _ (m a) _ (m b))⟩
    have c : Continuous φ := h.isChar.cont.comp_continuous ((map_continuous _).comp continuous_subtype_val) m
    refine .trans (wt_congr (.of_forall fun u => ?_) _) ((Fam.Hecke.wt_of_isAlg B.toZ h (g v)
      ⟨φ.toHomUnits, Units.continuous_iff.2 ⟨c, c.comp continuous_inv⟩⟩ one_pos (fun _ _ => rfl) s).trans (congrArg _ ?_))
    · rw [ClassFieldTheory₃.onUnits_eq _ (mk_art_eq_artin _ u).symm]
      exact Units.ext ((hX.idelic_inc h.isChar v u).trans (congrArg χ (CentralCharacterReciprocity.loc_eq ..).symm))
    rw [← mul_inv_cancel_left a (g v * _)]
    refine Fam.Aut.wt_mul h _ _ fun (x : K) => a.symm_apply_eq.2 (B.j.injective ((J s x).trans ?_))
    rw [← hX, ← source_j 𝔰, ← e, X.j_emb]; rfl
  let r : B.F₀ := ⟨B.root, IntermediateField.mem_adjoin_simple_self ℚ B.root⟩
  have := congrArg (· r) (X.emb_comp ⟨v, σ⟩)
  simp only [RingHom.comp_apply, e, show (algebraMap _ K r : Qb) = B.root from (IsScalarTower.algebraMap_apply _ K Qb r).symm] at this
  generalize side σ = t at this
  cases t <;> simp only [Quad.emb, ComplexEmbedding.conjugate_coe_eq, 𝔰.σ_eq, ← Qb.toComplex_conj, r] at this <;>
    simp [Base.side, B.mem_E₀, Qb.toC.injective this, B.conj_root_ne]

end ArtinSoluble.L.Op
