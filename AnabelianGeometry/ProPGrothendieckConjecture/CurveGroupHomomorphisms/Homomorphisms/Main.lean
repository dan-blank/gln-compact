import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Homomorphisms.GeometricKernelField

noncomputable section
namespace ProPGrothendieck
open IntermediateField
section
variable {K Ω E : Type} [Field K] [Field Ω] [Algebra K Ω] [Group E] [TopologicalSpace E] {L L' : IntermediateField K Ω}

theorem exists_open_subgroup_fixing_finset_image [Algebra.IsAlgebraic L Ω] {A : Type} (e : A → Ω) (B : Finset A) :
    ∃ U : Subgroup (Ω ≃ₐ[L] Ω), IsOpen (U : Set (Ω ≃ₐ[L] Ω)) ∧ ∀ s ∈ U, ∀ z ∈ B, s (e z) = e z := by
  refine ⟨⨅ z : B, MulAction.stabilizer _ (e z), ?_, fun s hs z hz => Subgroup.mem_iInf.1 hs ⟨z, hz⟩⟩
  rw [Subgroup.coe_iInf]
  exact isOpen_iInter_of_finite fun z => stabilizer_isOpen_of_isIntegral _

def hmH (ψ : (Ω ≃ₐ[L] Ω) →* E) : Ge L →* (Ge L).map ψ := ψ.subgroupMap (Ge L)

theorem qt_hmH_of_trivial_on_Nu (p : ℕ) (C) (ψ : (Ω ≃ₐ[L] Ω) →* E) (hψ : Continuous ψ) (hn : ∀ s ∈ MaxProPUnramifiedKernel L C p, ψ s.1 = 1) : IsStableUnramifiedProPQuotient L C p (hmH ψ) := by
  refine ⟨(hψ.comp continuous_subtype_val).subtype_mk _, ψ.subgroupMap_surjective _, fun s hs => Subtype.ext (hn s hs), ⟨?_⟩⟩
  rintro _ ⟨x, hx, rfl⟩ g
  refine ⟨⟨g * x * g⁻¹, normal_geometricGroup.conj_mem _ x.2 g⟩, Subtype.ext ?_, rfl⟩
  have : ψ x = 1 := congrArg Subtype.val hx
  change ψ (g * x * g⁻¹) = 1
  simp [this]

variable [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)]
  {φ : (Ω ≃ₐ[L] Ω) →* E} {j : (Ω ≃ₐ[L'] Ω) →* E}

theorem isFieldOfKernel_of_represents_tower {T e} (h : Rep L (hmH φ) T e) : hmR φ _ T e := by
  refine ⟨fun x => (h.1 x).trans ⟨fun a s hs h1 => a ⟨s, hs⟩ (Subtype.ext h1), fun a s hs => a s s.2 (congrArg Subtype.val hs)⟩,
    fun s hs d hd z => ?_, fun d => d.2⟩
  have : d = hmH φ ⟨s, hs⟩ := Subtype.ext hd.symm
  rw [this]; exact h.2 _ z

end

end ProPGrothendieck
