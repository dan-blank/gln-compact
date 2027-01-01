import ArtinConjecture.SolubleLayers.ZetaCocycles.Measure
import ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.FreeLevels

noncomputable section

namespace ArtinSoluble.Z

open Filter Ultra Topology Iwasawa

def ultrametricIntegerRing (F : Type) [NormedField F] [IsUltrametricDist F] : Subring F where
  carrier := {z | ‖z‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by simp
  add_mem' a b := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
  mul_mem' a b := (norm_mul _ _).trans_le (mul_le_one₀ a (norm_nonneg _) b)

variable {p : ℕ} [Fact p.Prime] {A R G : Type} [CommRing A] [CommRing R] [CommGroup G] [TopologicalSpace G]
  {B : Base p} {L L₁ : LimitField p} {π : ℕ → Form} {S T : Set (Place p)} {star : Bool} {w : Place p}
  {η : L.toSubgroup →ₜ* ℤ_[p]ˣ} {γ : L.toSubgroup →ₜ* G} {x : A →+* Ultra ℂ_[p]} {X : Family B L A} {X₁ : Family B L₁ A}

theorem wittSubring_le_integers : WittSubring p ≤ ultrametricIntegerRing ℂ_[p] :=
  Subring.topologicalClosure_minimal _ (Subring.closure_le.2 fun z ⟨n, hn, e⟩ =>
    (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero (by rintro rfl; simp at hn), e⟩).norm_eq_one.le)
    (isClosed_le continuous_norm continuous_const)

theorem norm_p_lt_one' : ‖(p : Ultra ℂ_[p])‖ < 1 := by
  rw [← map_natCast (algebraMap ℂ_[p] _), norm_const]; exact norm_p_lt_one

theorem Family.norm_le (hx : x ∈ X.pts) (a : A) : ‖x a‖ ≤ 1 := by
  obtain ⟨c, b, h, k⟩ := X.residue a
  rw [← sub_add_cancel a b, map_add]
  exact (ultrametricIntegerRing _).add_mem (X.norm_lt x hx _ k).le ((h x hx).norm_le (.of_forall fun m => wittSubring_le_integers (c m).2))

omit [Fact p.Prime] in
theorem UnrOut.frob_eq (h : UnrOut S γ) (hw : w ∉ S) {φ ψ : L.toSubgroup} (a : w.IsFrob L φ) (b : w.IsFrob L ψ) :
    γ φ = γ ψ := by simpa [inv_mul_eq_one] using h w hw (φ⁻¹ * ψ) (a.isFrob_iff.1 b).1

omit [Fact p.Prime] in
theorem UnrOut.incl (h : UnrOut S γ) (hL : L₁ ≤ L) : UnrOut S (γ.comp (incl hL)) := fun w hw _ hg => h w hw _ hg

theorem Family.conj [IsTopologicalGroup G] [CompactSpace G] {a : 𝔾 p} (ha : toAbsoluteGalois p a ∈ B.E) (hL : ∀ g ∈ L, a * g * a⁻¹ ∈ L)
    (hX : ∀ s, a⁻¹ * ofSeq p s ∈ L → X.Shares X fun m π => π.IsConj (s m)) (h : X.At S) (h' : X.At T)
    (hT : ∀ w, a • w ∈ T ↔ w ∈ S) (hη : UnrOut T η) (hγ : UnrOut T γ) :
    X.meas star T η γ = X.meas star S (η.comp (conjHom a hL)) (γ.comp (conjHom a hL)) := by
  obtain ⟨s, hs⟩ := L.exists_ofSeq a
  obtain ⟨l, e⟩ : ∃ l : L.toSubgroup, ofSeq p s = a * l := ⟨⟨_, hs⟩, by simp⟩
  have hL' : ∀ g ∈ L, ofSeq p s * g * (ofSeq p s)⁻¹ ∈ L := fun g hg => by
    simpa [e, mul_assoc] using hL _ (l * ⟨g, hg⟩ * l⁻¹).2
  have c : ∀ g, conjHom _ hL' g = conjHom a hL (l * g * l⁻¹) := fun g => Subtype.ext <| by
    change _ * _ * _ = _ * _ * _; simp [e, mul_assoc]
  refine ext_of_ev (P := fun x => x ∈ X.pts ∧ ∀ᶠ m in NatHyperfilter, (X.π x m).IsConj (s m) (X.π x m))
    (fun b k => hX s hs b fun x hx _ c => k x ⟨hx, c⟩) fun x ⟨hx, k⟩ ψ => ?_
  rw [h'.ev hη hγ hx, h.ev (η := η.comp (conjHom a hL)) (γ := γ.comp (conjHom a hL))
    (fun w hw g hg => hη (a • w) (by rwa [hT]) _ (Place.conj_mem_I_smul.2 hg))
    (fun w hw g hg => hγ (a • w) (by rwa [hT]) _ (Place.conj_mem_I_smul.2 hg)) hx,
    (h.seq hx).conj (star := star) (h'.seq hx) (fun w => by rw [e, mul_smul, hT, h.level.stable.smul_mem_iff l.2]) k hL']
  · simp only [c, map_mul (conjHom a hL), map_mul η, map_mul γ, map_inv, mul_inv_cancel_comm]; rfl
  · exact ((toGQ_ofSeq_mem_iff_eventually (p := p) B.E s).1 (by rw [e, map_mul]; exact mul_mem ha (X.le_E _ l.2))).mono (by simp)
  · exact hη.isLimFn_padicInt_char.mul (hγ.isLimFn.comp ((isLocallyConstant_of_ker (adicCont_bot.1 ψ.adicCont)).comp Units.val).continuous)

def toPadicComplexChar (η : L.toSubgroup →ₜ* ℤ_[p]ˣ) : L.toSubgroup →* ℂ_[p] :=
  (((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom).toMonoidHom.comp (Units.coeHom _)).comp η.toMonoidHom

def FiniteOrderCharacter.pull (ψ : FiniteOrderCharacter p (Cl L.toSubgroup S)) : L.toSubgroup →* ℂ_[p] := 
  (Units.coeHom _).comp (ψ.hom.comp (toCl _ S).toMonoidHom)

theorem FiniteOrderCharacter.isFinChar (ψ : FiniteOrderCharacter p (Cl L.toSubgroup S)) : IsFinChar S ψ.pull :=
  ⟨((isLocallyConstant_of_ker ψ.ker).comp Units.val).comp_continuous (toCl _ S).continuous, fun w hw g hg => by
    change (ψ.hom (toCl _ S g) : ℂ_[p]) = 1; simp [unrOut_toCl w hw g hg]⟩

local instance instFintypeQuot [IsTopologicalGroup G] [CompactSpace G] (U : OpenSubgroup G) : Fintype (G ⧸ U.toSubgroup) :=
  .ofFinite _

end ArtinSoluble.Z
