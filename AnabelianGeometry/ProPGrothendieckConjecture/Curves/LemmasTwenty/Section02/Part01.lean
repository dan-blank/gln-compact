import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part02

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.B
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements IsModelSubfield CentralizerFixesRootsOfUnity)
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂ PlaceLiesInLocalDisc LocalGaloisTower section12_lemma19 section12_lemma24 section12_lemma4 tower_isAlgebraic_adjoin_transcendental)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime]
theorem b1_rw {Y : L.Su p} {T : LocalGaloisTower (Qb p) Y.Q} {W : ResidueDisc₂ T.KK} {δ : RingAut T.KK} {g : padicAbsGaloisGroup p} (h : ∀ a ∈ W.A, δ a ∈ W.A) (e : ∀ c, δ (algebraMap _ _ c) = algebraMap _ _ (g c)) {a} (m : a ∈ L.LocalDiscRegularFunctions T W) : δ a ∈ L.LocalDiscRegularFunctions T W := by
  obtain ⟨c, c0, m⟩ := m
  refine ⟨g c, (map_ne_zero g).2 c0, ?_⟩
  rw [Algebra.smul_def, ← e, ← map_mul, ← Algebra.smul_def]
  exact m.map_of_comp_eq (δ.toRingHom.restrict W.A W.A h) δ.toRingHom (RingHom.ext fun _ => rfl)
theorem b1_im {F : Type} [Field F] (σ τ : RingAut F) (R : Set F) : ⇑(σ * τ) '' R = σ '' (τ '' R) := by rw [Set.image_image]; rfl
variable {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {N : Subfield T.KK} {B : Set T.KK} {σ : RingAut T.KK}
theorem b1_cm (h : σ ∈ InertialCentralizer T N B) (q : Y.Q) : Commute σ (T.af q) := (Subgroup.mem_centralizer_iff.1 h.1 _ ⟨q, rfl⟩).symm
theorem apply_eq_of_mem_inertialCentralizer (h : σ ∈ InertialCentralizer T N B) {a} (m : a ∈ B) : σ a = a := (_root_.mem_fixingSubgroup_iff _).1 h.2 a (.inl (.inr m))
theorem inertialCentralizerPResidual_le : InertialCentralizerPResidual T N B ≤ InertialCentralizer T N B := sInf_le ⟨le_rfl, by rw [Subgroup.subgroupOf_self]; infer_instance, ⟨0, by simp⟩, ∅, by simp⟩
variable {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {K I : Subgroup Y.Q} (c : Lc T N v D K I)
end
end ProPGrothendieck.CurveTowers.T.B
