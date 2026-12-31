import ArtinConjecture.AllFields.Lifts.IwasawaQuotients.Coordinates
import ArtinConjecture.AllFields.Lifts.IwasawaQuotients.JordanBlocks
import ArtinConjecture.AllFields.Lifts.ChangeOfLevelDefs
noncomputable section
namespace ArtinAllFields.GaloisLifts.Cut
open ArtinSoluble Iwasawa IsLocalRing Module Function
variable {p : ℕ} [Fact p.Prime] {α κ Γ : Type} [Field κ] [CharP κ p] [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ]

variable [PerfectRing κ p] [IsCoef p (WittVector p κ)] {I J : Ideal (Stalk p κ Γ)} {X Y : Set Γ} {η : Γ → κ}

def rs : Stalk p κ Γ →+* κ := WittVector.constantCoeff.comp (aug _ Γ).toRingHom

@[simp] theorem stalkResidue_algebraMap (w) : rs (algebraMap _ (Stalk p κ Γ) w) = WittVector.constantCoeff (p := p) w := by simp [rs]
@[simp] theorem stalkResidue_of (t) : rs (of _ t : Stalk p κ Γ) = 1 := by simp [rs]
theorem stalkResidue_eq_zero_iff {x : Stalk p κ Γ} : rs x = 0 ↔ x ∈ maximalIdeal _ :=
  SetLike.ext_iff.1 (ker_eq_maximalIdeal rs ((WittVector.constantCoeff_surjective p).forall.2 fun w => ⟨_, stalkResidue_algebraMap w⟩)) x

def IsDer (I : Ideal (Stalk p κ Γ)) (η : Γ → κ) : Prop := ∃ d : Stalk p κ Γ →+ κ,
  (∀ x y, d (x * y) = rs x * d y + d x * rs y) ∧ (∀ x ∈ I, d x = 0) ∧ (∀ w : WittVector p κ, d (algebraMap _ _ w) = 0) ∧ ∀ t, d (of _ t) = η t

theorem IsDer.mul (h : IsDer I η) (s t) : η (s * t) = η s + η t := by obtain ⟨d, l, -, -, e⟩ := h; simp [← e, l, add_comm]
theorem IsDer.exists_hom (h : IsDer I η) : ∃ f : Stalk p κ Γ →+* DualNumber κ, (I ≠ ⊤ → I ≤ RingHom.ker f) ∧
    (∀ w, f (algebraMap _ _ w) = .inl (WittVector.constantCoeff (p := p) w)) ∧ ∀ t, f (of _ t) = 1 + .inr (η t) := by
  obtain ⟨d, l, i, w, e⟩ := h
  have o : d 1 = 0 := by simpa using w 1
  exact ⟨⟨⟨⟨fun x => .inl (rs x) + .inr (d x), by simp [o]⟩, fun x y => by ext <;> simp [l]⟩, by simp, fun x y => by ext <;> simp⟩,
    fun n x m => by simp [i x m, stalkResidue_eq_zero_iff.2 (le_maximalIdeal n m)], by simp [w], by simp [e]⟩

theorem mem_tan : η ∈ tan I X ↔ IsDer I η ∧ ∀ t ∈ X, η t = 0 := by
  refine ⟨fun h => ?_, fun ⟨h, z⟩ => ?_⟩
  · refine ⟨?_, (Submodule.span_le (p := van κ X)).2 (fun _ h => h.1) h⟩
    induction h using Submodule.span_induction with
    | mem η h =>
      obtain ⟨-, f, i, w, e⟩ := h
      have : rs = (TrivSqZeroExt.fstHom κ κ κ).toRingHom.comp f := ringHom_ext' ⊥ (by simp) (by simp) (by simp [w]) (by simp [e])
      exact ⟨.mk' (fun x => (f x).snd) (by simp), by simp [this], fun x m => by simp [show f x = 0 from i m], by simp [w], by simp [e]⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ a b =>
      obtain ⟨d, l, i, w, e⟩ := a
      obtain ⟨d', l', i', w', e'⟩ := b
      exact ⟨d + d', fun x y => by simp [l, l']; ring, fun x m => by simp [i x m, i' x m], by simp [w, w', e, e']⟩
    | smul c _ _ a =>
      obtain ⟨d, l, i, w, e⟩ := a
      exact ⟨c • d, fun x y => by simp [l]; ring, fun x m => by simp [i x m], by simp [w, e]⟩
  · obtain rfl | n := eq_or_ne I ⊤
    · obtain ⟨d, -, i, -, e⟩ := h
      exact (funext fun t => (i _ trivial).symm.trans (e t) : 0 = η) ▸ zero_mem _
    · exact Submodule.subset_span ⟨z, h.exists_hom.imp fun f k => ⟨k.1 n, k.2⟩⟩

instance : Module.Finite κ (tan I X) := by
  obtain ⟨s, hs⟩ := IsFiniteZpModule.fg (p := p) (G := Γ)
  refine .of_injective ((LinearMap.funLeft κ κ (Subtype.val : s → Γ)).domRestrict _) ((injective_iff_map_eq_zero _).2 fun η z => ?_)
  obtain ⟨f, -, -, e⟩ := (mem_tan.1 η.2).1.exists_hom
  have k (t) : t ∈ ones (RingHom.ker f) ↔ η.1 t = 0 := by simp [mem_ones, e, TrivSqZeroExt.ext_iff]
  exact Subtype.ext <| funext fun t => (k t).1 <|
    Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun t m => (k t).2 (congrFun z ⟨t, m⟩)) (isClosed_ones _ p) (hs t)

end ArtinAllFields.GaloisLifts.Cut
