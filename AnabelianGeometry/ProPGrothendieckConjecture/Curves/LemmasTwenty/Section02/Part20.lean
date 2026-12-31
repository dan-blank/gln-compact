import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part24
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part26

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.B
open Filter IntermediateField ProPGrothendieck.CurveTowers.F Multiplicative
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements IsModelSubfield)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup Kx)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {Q I : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {U : OpenSubgroup Q} (x : I → U.toSubgroup) (n : I → ℕ)
theorem lt_cl : IsClosed (Kx x n : Set Q) := Subgroup.isClosed_topologicalClosure _
theorem conj_mem_normal_closure_powers {u k : Q} (hu : u ∈ U) (hk : k ∈ Kx x n) : u * k * u⁻¹ ∈ Kx x n := by
  refine map_mem_closure (f := fun k => u * k * u⁻¹) (by fun_prop) hk ?_
  rintro _ ⟨y, m, rfl⟩
  exact ⟨_, Subgroup.normalClosure_normal.conj_mem y m ⟨u, hu⟩, rfl⟩
end
theorem mem_fixedField_iff_forall_action {k F G : Type} [Field k] [Field F] [Algebra k F] [Group G] [TopologicalSpace G] {af : G →* RingAut F} (h : AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Lin k af) (V : Subgroup G) (z : F) : z ∈ fx k af V ↔ ∀ d ∈ V, af d z = z :=
  ⟨fun m d o => adjoin_induction k (p := fun z _ => af d z = z) (s := {z | ∀ d ∈ V, af d z = z}) (fun _ a => a d o) (h.1 d) (fun _ _ _ _ a b => by rw [map_add, a, b]) (fun _ _ a => by rw [map_inv₀, a]) (fun _ _ _ _ a b => by rw [map_mul, a, b]) m,
    fun m => subset_adjoin _ _ m⟩
variable {p : ℕ} [Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q}
theorem lt_top {G F : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Field F] (ρ : G →* RingAut F) (h : ∀ a, IsOpen {g | ρ g a = a}) :
    T2Space (G ⧸ ρ.ker) ∧ TotallyDisconnectedSpace (G ⧸ ρ.ker) ∧ ∀ a, IsOpen {g | QuotientGroup.kerLift ρ g a = a} := by
  have op : ∀ a b : F, IsOpen {g : G ⧸ ρ.ker | QuotientGroup.kerLift ρ g a = b} := fun a b => (QuotientGroup.isQuotientMap_mk _).isOpen_preimage.1 (isOpen_iff_forall_mem_open.2 fun d m =>
    ⟨(d⁻¹ * ·) ⁻¹' {g | ρ g a = a}, fun g o => by
      have : ρ (d⁻¹ * g) a = a := o
      rw [map_mul, map_inv, RingAut.mul_apply] at this
      exact ((RingEquiv.symm_apply_eq _).1 this).trans m, (h a).preimage (continuous_const_mul _), show ρ (d⁻¹ * d) a = a by rw [inv_mul_cancel, map_one]; rfl⟩)
  let _ : TopologicalSpace F := ⊥
  have : DiscreteTopology F := ⟨rfl⟩
  have cF : Continuous fun (g : G ⧸ ρ.ker) (a : F) => QuotientGroup.kerLift ρ g a := continuous_pi fun a => continuous_discrete_rng.2 (op a)
  have iF : Function.Injective fun (g : G ⧸ ρ.ker) (a : F) => QuotientGroup.kerLift ρ g a := fun g g' e => QuotientGroup.kerLift_injective ρ (RingEquiv.ext (congrFun e))
  exact ⟨.of_injective_continuous iF cF, ⟨isTotallyDisconnected_of_image cF.continuousOn iF (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩, fun a => op a a⟩
theorem lt_alg {k E F : Type} [Field k] [Field E] [Field F] [Algebra k E] [Algebra k F] (ι : E →ₐ[k] F) (x : E) (h : Algebra.IsAlgebraic k⟮ι x⟯ F) : Algebra.IsAlgebraic k⟮x⟯ E := ⟨fun a => by
  have e : (k⟮x⟯).map ι = k⟮ι x⟯ := by rw [adjoin_map, Set.image_singleton]
  let f := ((k⟮x⟯.equivMap ι).trans (equivOfEq e)).toRingEquiv
  exact IsAlgebraic.of_ringHom_of_comp_eq f.toRingHom ι.toRingHom (h.1 (ι a)) f.surjective ι.toRingHom.injective (RingHom.ext fun _ => rfl)⟩
theorem lt_der {k E : Type} [Field k] [Field E] [Algebra k E] (D : Derivation k E E) (F : IntermediateField k E) (h : ∀ a ∈ F, D a ∈ F) : ∃ D' : Derivation k F F, ∀ a, (D' a).1 = D a :=
  ⟨.mk' ⟨⟨fun a => ⟨D a, h a a.2⟩, fun a b => Subtype.ext (map_add D a.1 b.1)⟩, fun c a => Subtype.ext (D.map_smul c a.1)⟩ fun a b => Subtype.ext (D.leibniz a.1 b.1), fun _ => rfl⟩
theorem lt_grp {E F : Type} [Field E] [Field F] (ι : E → F) (Z : Subgroup (RingAut F)) : ∃ Γ : Subgroup (RingAut E), ∀ γ, γ ∈ Γ ↔ ∃ σ ∈ Z, ∀ a, ι (γ a) = σ (ι a) :=
  ⟨⟨⟨⟨{γ | ∃ σ ∈ Z, ∀ a, ι (γ a) = σ (ι a)}, fun ⟨σ, s, e⟩ ⟨τ, t, g⟩ => ⟨σ * τ, mul_mem s t, fun z => by rw [RingAut.mul_apply, RingAut.mul_apply, e, g]⟩⟩, 1, one_mem _, fun _ => rfl⟩,
    fun {a} ⟨σ, s, e⟩ => ⟨σ⁻¹, inv_mem s, fun z => ((RingEquiv.symm_apply_eq σ).2 ((congrArg ι (a.apply_symm_apply z)).symm.trans (e _))).symm⟩⟩, fun _ => Iff.rfl⟩
end ProPGrothendieck.CurveTowers.T.B
