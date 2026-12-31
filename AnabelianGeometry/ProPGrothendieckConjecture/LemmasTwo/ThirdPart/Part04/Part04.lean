import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part04.Statements
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part05.Lemmas.Part12

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.I
open Function Module IntermediateField ProPGrothendieck.AbsoluteGenusZero Filter Topology Cardinal Submodule
section
variable {p l : ℕ} [Fact p.Prime] [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] {S S' Γ : Set G} (μ : ℂ_[p] ≃+* ℂ_[l])
theorem hasTopPowerWeightCofinally_of_mem_span (v : span ℂ_[p] (AbsoluteGenusZero.PadicComplexHoms p S)) : v.1 ∈ AbsoluteGenusZero.PadicComplexHoms p S := span_induction (fun _ => id) ⟨continuous_zero, by simp, by simp⟩ (fun _ _ _ _ a b => ⟨a.1.add b.1, by simp [a.2.1, b.2.1, add_add_add_comm], fun x o => by simp [a.2.2 x o, b.2.2 x o]⟩)
  (fun c _ _ a => ⟨a.1.const_smul c, by simp [a.2.1, mul_add], fun x o => by simp [a.2.2 x o]⟩) v.2
theorem span_hasTopPowerWeightCofinally_ext_dense (d : Dense Γ) {v w : span ℂ_[p] (AbsoluteGenusZero.PadicComplexHoms p S)} (h : ∀ u ∈ Γ, v.1 u = w.1 u) : v = w := Subtype.ext ((hasTopPowerWeightCofinally_of_mem_span v).1.ext_on d (hasTopPowerWeightCofinally_of_mem_span w).1 h)
variable {A B A' B' : Type} [AddCommGroup A] [Module ℂ_[p] A] [AddCommGroup B] [Module ℂ_[p] B] [AddCommGroup A'] [Module ℂ_[l] A'] [AddCommGroup B'] [Module ℂ_[l] B']
variable {μ}
end
section
variable {k F : Type} [Field k] [Field F] [Algebra k F] {ι : k →+* ℂ} {C C' : IntermediateField k F}
variable (ι C) in
def GeometricLoops : Set (Ge C) := {u | ∃ P, PathJoinedEmbeddings ι P (P ∘ u.1)}
theorem pathJoinedEmbeddings_comp {b : RingAut F} {g : k →+* k} (h : ∀ c, b (algebraMap _ _ c) = algebraMap _ _ (g c)) {P Q} (j : PathJoinedEmbeddings ι P Q) : PathJoinedEmbeddings (ι.comp g) (P ∘ b) (Q ∘ b) :=
  (j.map (f := (· ∘ b)) (by fun_prop)).mono (by rintro _ ⟨_, ⟨φ, rfl, rfl⟩, rfl⟩; exact ⟨φ.comp b.toRingHom, rfl, RingHom.ext fun c => congrArg φ (h c)⟩)
theorem mem_loops_comp_of_intertwining {b : RingAut F} {g : k →+* k} (h : ∀ c, b (algebraMap _ _ c) = algebraMap _ _ (g c)) {u : Ge C} {u' : Ge C'} (e : ∀ z, u.1 (b z) = b (u'.1 z)) : u ∈ GeometricLoops ι C → u' ∈ GeometricLoops (ι.comp g) C' :=
  fun ⟨P, j⟩ => ⟨_, (funext fun z => congrArg P (e z) : (P ∘ u.1) ∘ b = (P ∘ b) ∘ u'.1) ▸ pathJoinedEmbeddings_comp h j⟩
theorem continuous_galois_of_intertwining {X : Type} [TopologicalSpace X] (cv : Cv C ∅) {u : X → Ge C} {u' : X → Ge C'} (c : Continuous u) (b : RingAut F) (e : ∀ x z, (u' x).1 (b z) = b ((u x).1 z)) : Continuous u' :=
  have := cv.2.2.2.1; continuous_induced_rng.2 (CurveTowers.e1_cont _ fun x => b.surjective.forall.2 fun z => (((CurveTowers.e1_gal z).comp_continuous (continuous_subtype_val.comp c)).eventually_eq x).mono fun y o => (e ..).trans ((congrArg b o).trans (e ..).symm))
variable [IsAlgClosed k] [IsAlgClosed F]
theorem dense_loops_of_complexCurvesConnected [Countable k] (dn : ComplexCurvesConnected) (cv : Cv C ∅) : Dense (GeometricLoops ι C) := fun u => mem_closure_iff_nhds.2 fun s o => by
  obtain ⟨⟨P, j⟩, h⟩ := dn k F ι C cv
  obtain ⟨t, a, b⟩ := (mem_nhds_induced ..).1 ((continuous_const_mul u).tendsto' 1 u (mul_one u) o)
  obtain ⟨E, _, d⟩ := (krullTopology_mem_nhds_one_iff C F t).1 a
  obtain ⟨w, m, q⟩ := h _ P ⟨E.fixingSubgroup.comap (Ge C).subtype, E.fixingSubgroup_isOpen.preimage continuous_subtype_val⟩ (pathJoinedEmbeddings_comp (b := u.1.toRingEquiv) (g := .id k) (u.1.restrictScalars k).commutes j) j
  exact ⟨u * w, b (d m), P, q⟩
end
end ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.I
