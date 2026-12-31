import ArtinConjecture.SolubleLayers.CharacterMainConjecture.FunctionalEquation
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.TrivialCharacter
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.Limit
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.Galois
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.Moment
import ArtinConjecture.SolubleLayers.ZetaCocycles.Identities
import ArtinConjecture.SolubleLayers.ZetaCocycles.PlacesAboveP
import ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Measures

noncomputable section
namespace ArtinSoluble.C
open Z Iwasawa System Filter MatRep

variable {p : ℕ} [Fact p.Prime] {B : Base p} {star : Bool} {E : ImagQuad p} {K L : LimitField p} {S T : Set (Place p)}
  {π π₁ : ℕ → Form} {W : Type} [CommRing W]

variable (B K π) in
structure Triv : Prop where
  le : ∀ g ∈ K, toAbsoluteGalois p g ∈ B.E
  field : IsFieldSeq K.toSubgroup fun m => (π m).G
  eventuallyIsPadicAvatar : ∀ᶠ m in NatHyperfilter, (π m).IsPadicAvatar B.ι 1

structure IsCoeff (x : W →+* Ultra ℂ_[p]) : Prop where
  inj : Function.Injective x
  lt : ∀ a, ¬ IsUnit a → ‖x a‖ < 1
  consts : ∀ c : ℕ → WittSubring p, ∃ b, Ultra.HasLim (fun m => (c m : ℂ_[p])) (x b)

variable (B) in
def KatzFE : Prop := ∀ (W : Type) [CommRing W] [CA.IsCNL W] [PComplete p W] [Algebra ℤ_[p] W] (x : W →+* Ultra ℂ_[p]), IsCoeff x →
  ∀ star (K : LimitField p) π T, Triv B K π → IsLevel K.toSubgroup T → Good K.toSubgroup T → ∀ θ θ' d,
    B.IsMeas star π T x 1 (toCl K.toSubgroup T) θ → B.IsMeas (!star) π T x 1 (toCl K.toSubgroup T) θ' → IsDagger d → Associated θ (d θ')

theorem Fits.conj (h : Fits B star E) : Fits B (!star) E.star := by
  obtain ⟨v, hv, g, hg, e⟩ := h.place
  refine ⟨h.field, toAbsoluteGalois p (complexConjugation p) • v, ?_, complexConjugation p * g * (ofAbsGaloisRat p (toAbsoluteGalois p (complexConjugation p)))⁻¹, by simp [hg], ?_⟩
  · rw [← B.smul_P (a := toAbsoluteGalois p (complexConjugation p)) (star := star) (star' := !star) (by rw [← h.field]; simpa using E.complex 1)]
    exact Set.smul_mem_smul_set hv
  · rw [← Place.ofAbsGaloisRat_smul_ofQ, ← mul_smul, inv_mul_cancel_right, mul_smul, ← e]; rfl

theorem exists_triv (h : ∀ g ∈ K, toAbsoluteGalois p g ∈ B.E) : ∃ π, Triv B K π := by
  obtain ⟨V, hV, o⟩ := Cheb.exists_seq K
  obtain ⟨π, e⟩ := (o.mono fun m h => show ∃ π : Form, π.G = V m ∧ _ from exists_trivial B.ι ⟨V m, h.1⟩).choice
  exact ⟨π, h, fun s => (hV s).trans (eventually_congr (e.mono fun m h => by simp [h.1])), e.mono fun _ h => h.2⟩

theorem Triv.seq (h : Triv B K π) (z : OneFormMeasureTheorem B) (hS : IsLevel K S) : Seq B K π S := ⟨z, h.le, h.field, hS⟩

theorem Triv.H (h : Triv B K π) : ∀ᶠ m in NatHyperfilter, ∀ v, (π m).H B.ι v = 1 - .X :=
  h.eventuallyIsPadicAvatar.mono fun m a v => by simp [Form.H, (trivial_euler a v).2]

theorem Triv.isBC (h : Triv B K π) (k : Triv B L π₁) (hL : L ≤ K) : ∀ᶠ m in NatHyperfilter, (π m).IsBC (π₁ m) := by
  filter_upwards [h.eventuallyIsPadicAvatar, k.eventuallyIsPadicAvatar, h.field.le k.field hL] with m a b le
  exact ⟨le, .of_forall fun v => ⟨{1}, by simp [(trivial_euler a v).2, (trivial_euler b v).2, ofRoots]⟩⟩

variable {x : W →+* Ultra ℂ_[p]} {ω : K.toSubgroup →ₜ* ℤ_[p]ˣ}

variable (B star π x ω) in
def theta (S : Set (Place p)) : Iwasawa W (Cl K.toSubgroup S) :=
  Classical.epsilon (B.IsMeas star π S x (fun g => ofZp p (ω g)) (toCl K.toSubgroup S))

theorem Triv.isMeas (h : Triv B K π) (z : OneFormMeasureTheorem B) (c : IsCoeff x) (hS : IsLevel K S) (hω : UnrOut S ω) :
    B.IsMeas star π S x (fun g => ofZp p (ω g)) (toCl K.toSubgroup S) (theta B star π x ω S) := by
  have s := h.seq z hS
  have key : ∀ f : K.toSubgroup → Ultra ℂ_[p], IsLimFn S f → (∀ g, ∃ a, f g = ofZp p a) → ∃ a, x a = B.lim star π S f := fun f hf r => by
    choose a ha using r
    obtain ⟨S', hS'⟩ := s.exists_set
    obtain ⟨F, F1, F2, F3⟩ := exists_closed_subfield_integers_eq p
    obtain ⟨f', f1, f2, f3⟩ := hf.exists_seq' h.field hS' (fun g _ => algebraMap ℚ_[p] ℂ_[p] (a g)) fun g => ha g ▸ .const _
    have mem : ∀ m g, f' m g ∈ WittSubring p := fun m g => (f3 m g).elim fun _ e => e ▸ algebraMap_mem_wittSubring _
    have : ∀ᶠ m in NatHyperfilter, ∃ c : WittSubring p, ↑c = B.katz star (π m) (S' m) (f' m) := by
      filter_upwards [s.ae_le, s.modulus star hS', h.eventuallyIsPadicAvatar, h.H, f2] with m le md av H fn
      refine ⟨⟨_, F3 _ (z.rational _ _ _ _ le md F F1 F2 (fun v _ => ⟨(trivial_euler av v).1, fun i => ?_⟩) _ fn fun g _ => mem m g) ?_⟩, rfl⟩
      · rw [H, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X]; split_ifs <;> simp
      · apply (z.isKatz _ _ _ _ le md).1 <;> first | exact fn | exact fun g _ => wittSubring_le_integers (mem m g)
    obtain ⟨u, hu⟩ := this.choice
    exact (c.consts u).imp fun b hb => (hb.congr hu).unique (s.hasLim star hf.cont hS' f1 f2)
  obtain ⟨θ, hθ⟩ := exists_isMeas (P := (· = x)) (star := star) (π := fun _ => π) (fun a h => (map_eq_zero_iff x c.inj).1 (h x rfl))
    (fun _ _ => s) hω.isLimFn_padicInt_char unrOut_toCl fun U d => (key _ (hω.isLimFn_padicInt_char.ite unrOut_toCl U d) fun g => by
      split_ifs; exacts [⟨_, rfl⟩, ⟨0, by simp⟩]).imp fun a e _ k => by rw [k, e]
  exact Classical.epsilon_spec ⟨θ, hθ x rfl⟩

theorem Triv.ev (h : Triv B K π) (z : OneFormMeasureTheorem B) (c : IsCoeff x) (hS : IsLevel K S) (hω : UnrOut S ω) (ψ : FiniteOrderCharacter p _) :
    ψ.ev x (theta B star π x ω S) = B.lim star π S fun g => ofZp p (ω g) * ψ.u (toCl _ S g) :=
  ((h.seq z hS).isMeas_iff hω.isLimFn_padicInt_char unrOut_toCl).1 (h.isMeas z c hS hω) ψ

theorem IsCoeff.ext (c : IsCoeff x) {a b : Iwasawa W (Cl K.toSubgroup S)} (h : ∀ ψ : FiniteOrderCharacter p _, ψ.ev x a = ψ.ev x b) : a = b :=
  ext_of_ev (P := (· = x)) (fun _ h => (map_eq_zero_iff x c.inj).1 (h x rfl)) fun _ e => e ▸ h

theorem IsCoeff.root (c : IsCoeff x) (hp : p ≠ 2) {u : ℂ_[p]} (h : u ^ 4 = 1) : ∃ a : Wˣ, x a = algebraMap _ _ u := by
  obtain ⟨a, ha⟩ := c.consts fun _ => ⟨u, Subring.le_topologicalClosure _ (Subring.subset_closure ⟨4, fun d =>
    hp (Nat.prime_eq_prime_of_dvd_pow (m := 2) Fact.out Nat.prime_two d), h⟩)⟩
  have e := ha.unique (.const u)
  exact ⟨.ofPowEqOne a 4 (c.inj (by rw [map_pow, e, ← map_pow, h]; simp)) (by simp), e⟩

variable [CA.IsCNL W] [PComplete p W] [Algebra ℤ_[p] W]

theorem sign_cases {u : ℤ_[p]ˣ} (h : u ^ 2 = 1) : u = 1 ∨ u = -1 := (sq_eq_one_iff.1 (congrArg Units.val h : u.1 ^ 2 = 1)).imp (Units.ext ·) (Units.ext ·)

theorem IsCh.finCh [Algebra W (Ultra ℂ_[p])] {χ : K.toSubgroup →* (Ultra ℂ_[p])ˣ} (h : IsCh T χ) :
    ∃ ψ : FiniteOrderCharacter p (Cl K.toSubgroup T), (∀ g, ψ.u (toCl _ T g) = χ g) ∧ ∀ a, pt W T χ a = ψ.ev (algebraMap W _) a := by
  obtain ⟨ν, o, hν⟩ := h.exists_lift
  have : ∀ g, ∃ a, algebraMap ℂ_[p] (Ultra ℂ_[p]) a = ν g := (toCl_surjective _ _).forall.2 fun g =>
    minpoly.mem_range_of_degree_eq_one _ _ (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible (.of_pow h.orderOf_pos (by
      rw [hν, ← Units.val_pow_eq_pow_val, apply_pow_orderOf]; exact isIntegral_one))))
  choose f hf using this
  have i := (algebraMap ℂ_[p] (Ultra ℂ_[p])).injective
  obtain ⟨ψ, e⟩ : ∃ ψ : FiniteOrderCharacter p (Cl K.toSubgroup T), ∀ g, ψ.u g = ν g :=
    ⟨⟨MonoidHom.toHomUnits ⟨⟨f, i (by simp [hf])⟩, fun _ _ => i (by simp [hf])⟩, ⟨_, o⟩,
      fun g (hg : ν g = 1) => Units.ext (i (by simp [hf, hg]))⟩, fun g => Units.ext (hf g)⟩
  exact ⟨ψ, by simp [e, hν], fun a => (DFunLike.congr_fun (h.eq_pt ⟨ψ.ev (algebraMap W _), by simp⟩ (by simp [e, hν])) a).symm⟩

variable (W ω) in
abbrev toW : K.toSubgroup →* Wˣ := (Units.map (algebraMap ℤ_[p] W).toMonoidHom).comp ω.toMonoidHom

theorem sign_lc (sq : ∀ g, ω g ^ 2 = 1) : IsLocallyConstant ω := (IsLocallyConstant.iff_exists_open _).2 fun g =>
  ⟨_, (isOpen_ne (x := -ω g)).preimage ω.continuous, units_ne_neg_self _, fun y (h : ω y ≠ -ω g) => by
    rcases sign_cases (sq g) with a | a <;> rcases sign_cases (sq y) with b | b <;> simp [a, b] at h ⊢⟩

variable (W) in
theorem isRep_sign (sq : ∀ g, ω g ^ 2 = 1) (hS : IsLevel K S) (hω : UnrOut S ω) :
    ((ofChar (universalChar W K.toSubgroup S)).twist ((Units.map (algebraMap W _).toMonoidHom).comp (toW W ω))).IsRep (Iwasawa W (Cl K.toSubgroup S)) S :=
  (isRep_universalChar W hS).twist (.of_isLocallyConstant ((sign_lc sq).comp fun u => algebraMap W _ (algebraMap ℤ_[p] W u)))
        fun g ⟨w, hw, hg⟩ => by simp [hω w hw g hg]

end ArtinSoluble.C
