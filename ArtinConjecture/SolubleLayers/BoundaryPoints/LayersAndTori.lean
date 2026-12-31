import ArtinConjecture.SolubleLayers.BoundaryPoints.Torus
import ArtinConjecture.SolubleLayers.BoundaryPoints.Twist
import ArtinConjecture.SolubleLayers.BoundaryPoints.Tori
import ArtinConjecture.SolubleLayers.BoundaryPoints.Layers.RegularElements
import ArtinConjecture.SolubleLayers.BoundaryPoints.Enlargement
import ArtinConjecture.SolubleLayers.BoundaryPoints.Jet
import ArtinConjecture.SolubleLayers.BoundaryPoints.Layers.Tori
noncomputable section
namespace ArtinSoluble.D
open Lines Matrix Filter
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {D : Fields p} {Y : Data D} {L L' : D.TotallyRealLayer} {J B B' W : Finset (Marked p)} {q : Marked p}

namespace Fields.TotallyRealLayer
variable (L)
theorem isConj : IsConj L.K D.g₀ := by
  have f : D.g₀ ∈ L.F.toSubgroup := D.Ω_le _ L.reach D.g₀_mem
  have c := LayerAuxiliary.isConj D
  exact ⟨fun x => and_congr (c.conj x) (Place.Aux.conj_iff f x), fun h => c.not_mem h.1, ⟨c.sq, L.F.mul_mem f f⟩, c.eps⟩
variable {L}
theorem Abelian.finite (h : L.Abelian L') : (L.chars L').Finite := LayerAuxiliary.finite h
theorem isReal_one : L.IsReal 1 := ⟨by simp, ⟨0, by simp⟩, by simp⟩
@[simp] theorem ram_one : L.ram 1 = ∅ := by simp [ram]
theorem IsReal.ram {η} (h : L.IsReal η) : IsPrimeSet L.K (L.ram η) ∧ ∀ w ∈ L.ram η, w.IsFixed := by
  obtain ⟨M, hM⟩ := LayerAuxiliary.exists_field _ h.isOpen
  obtain ⟨S, s1, s2⟩ := M.exists_level
  exact ⟨⟨fun γ k w ⟨g, a, b⟩ => ⟨⟨γ, k⟩ * g * ⟨γ, k⟩⁻¹, Place.conj_mem_I_smul.2 a, by simpa using b⟩,
    s1.finite.subset (Set.image_mono fun w ⟨g, a, b⟩ => by_contra fun n => b ((hM g).1 (s2 w n a)))⟩,
    fun w ⟨g, a, b⟩ => by_contra fun n => b (h.triv g (D.Ω_fixed _ (Place.IsMoving.toAbsoluteGalois_eq_one_of_mem_inertia n a)))⟩
end Fields.TotallyRealLayer

structure Data.Above (Y : Data D) (L L' : D.TotallyRealLayer) (B B' : Finset (Marked p)) : Prop where
  isTestPrimeSet₂ : Y.Probes L' B'
  eq : ∀ T, lev L'.K T B' = lev L.K T B
  card : B'.card = L'.K.toSubgroup.relIndex L.K * B.card

theorem Data.Probes.mono (h : Y.Probes L B) (k : J ⊆ B) : Y.Probes L J := ⟨fun q a => h.1 q (k a), h.2.mono k⟩
instance LayerAuxiliary.N_normal : (Y.N.subgroupOf L.K).Normal := ⟨fun _ n g => LayerAuxiliary.N_conj g.2.1 n⟩

theorem LayerAuxiliary.H_θ (h) (m : h ∈ Y.N.subgroupOf L.K ⊓ commutator L.G) : L.isConj.θ h ∈ Y.N.subgroupOf L.K ⊓ commutator L.G :=
  ⟨LayerAuxiliary.N_θ m.1, (Abelianization.ker_of L.G).le (Abelianization.commutator_subset_ker (Abelianization.of.comp L.isConj.θ) m.2)⟩

namespace Torus
variable (𝒯 : Torus Y L) {R : Type} [CommRing R] [Algebra ℤ_[p] R]

def frame : Frame L.G where
  H := Y.N.subgroupOf L.K ⊓ commutator L.G
  normal := inferInstance
  θ := L.isConj.θ
  σ := 𝒯.σ
  θ_mem := LayerAuxiliary.H_θ
  θ_surj := fun h m => ⟨_, LayerAuxiliary.H_θ _ (Subgroup.Normal.conj_mem' inferInstance h m L.isConj.φ),
    Subtype.ext (by simp only [IsConj.coe_θ, Subgroup.coe_mul, Subgroup.coe_inv, IsConj.coe_φ]; group)⟩
  central := fun g => ⟨Subgroup.commutator_le_left (Y.N.subgroupOf L.K) ⊤
      (Subgroup.commutator_mem_commutator (g₁ := 𝒯.σ) 𝒯.σ_mem (Subgroup.mem_top g)),
    Subgroup.commutator_mem_commutator (Subgroup.mem_top 𝒯.σ) (Subgroup.mem_top g)⟩

theorem anti_l (i) : L.isConj.Anti (𝒯.l i) := fun x => (𝒯.coord i).anti x _ rfl

theorem testPrime_mem_lines (h : Y.IsTestPrime q) : q ∈ 𝒯.Lines := by
  have s := LayerAuxiliary.isStd_of_isProbe L h
  obtain ⟨y, r, f, e⟩ := h.frob
  have m := LayerAuxiliary.regular_mem L r
  refine ⟨s, fun k => (LayerAuxiliary.isConj D).not_mem ?_,
    fun i => (𝒯.anti_l i).sq (𝒯.coord i).hom m (by rwa [inK_of_mem s.isFrob.1]), ?_⟩
  · simpa using D.K.mul_mem (D.K.inv_mem m.1) (𝒯.modulus.split _ k ⟨Place.Aux.frob_mem f, D.Ω_galois.le (LayerAuxiliary.regular_Ω r)⟩)
  · obtain ⟨γ, k, x, n, rfl⟩ := r
    exact ⟨γ, k, _, mul_mem n (LayerAuxiliary.N_θ n), by simp [e, mul_assoc]⟩
theorem new (h : Y.Probes L J) : New L.K 𝒯.S J := ⟨fun q a => (𝒯.testPrime_mem_lines (h.1 q a)).1, fun q a => (𝒯.testPrime_mem_lines (h.1 q a)).2.1, h.2⟩
structure IsTwist (χ η : L.G →* Rˣ) : Prop where
  conj : ∀ g, (χ g * χ (L.isConj.θ g) : R) = algebraMap ℤ_[p] R (eps p g) * η g ^ 2
  real : ∀ g : L.G, ↑g ∈ D.Ω → η g = 1
  triv : ∀ g : L.G, ↑g ∈ D.Ω → (∀ i, 𝒯.l i g = 0) → χ g = 1

theorem norm_twist (ξ) {η} (h : L.IsReal η) (g) : ‖((𝒯.twist ξ * η) g : Qp p) - 1‖ < 1 := TorAux.norm_twist 𝒯 ξ h g

variable {𝒯} {χ η : L.G →* Rˣ} {f : Y.𝕋 →+* R}

theorem IsTwist.line (h : 𝒯.IsTwist χ η) (hf : Y.Extends f) (hq : q ∈ 𝒯.Lines) : χ (inK _ q.φ) = 1 ∧
    (∃ ℓ, IsLineMat 1 ((Y.rep L f).twist χ (inK _ q.φ)) ℓ 0 0) ∧ ((Y.rep L f).twist χ (inK _ q.φ)).charpolyRev.eval 1 = 0 ∧
    IsUnit (((Y.rep L f).twist χ (inK _ q.φ)).charpolyRev.derivative.eval 1) := by
  obtain ⟨o, ℓ, l⟩ := LayerAuxiliary.rep_line L hf (φ := inK _ q.φ) (by rw [inK_of_mem hq.1.isFrob.1]; exact hq.2.2.2)
  have e := h.triv _ o hq.2.2.1
  simp only [MatRep.twist_apply, e, Units.val_one, one_smul, true_and]
  exact ⟨⟨ℓ, l⟩, LayerAuxiliary.line_root l⟩

theorem IsTwist.setting (h : 𝒯.IsTwist χ η) (hf : Y.Extends f) (hσ : ∀ n, 0 < n → IsUnit ((χ 𝒯.σ : R) ^ n - 1))
    {U} (hU : U = (Y.rep L f).twist χ) : ∃ M ℓ e, IsLineMat 1 M ℓ 0 0 ∧ M *ᵥ e = e ∧
    TwistSetting U (U.tate ℤ_[p]) {q ∈ 𝒯.Lines | U (inK _ q.φ) = M} ℓ e L.isConj 𝒯.frame (χ 𝒯.σ) ↑(χ 𝒯.σ)⁻¹ := by
  have u : ∀ g, U g = (χ g : R) • Y.rep L f g := fun g => hU ▸ rfl
  have uN : ∀ g : L.G, ↑g ∈ Y.N → U g = (χ g : R) • 1 := fun g n => by rw [u, LayerAuxiliary.rep_N L hf n]
  have tN : ∀ g : L.G, ↑g ∈ Y.N → U.tate ℤ_[p] g = (↑(χ g)⁻¹ : R) • 1 := fun g n => by
    simp [MatRep.tate_apply, epsChar_eq_one (LayerAuxiliary.eps_eq_one_of_toGQ_eq_one n.1), uN g⁻¹ (Y.N.inv_mem n)]
  have cH : ∀ g ∈ 𝒯.frame.H, χ g = 1 := fun g m => Abelianization.commutator_subset_ker χ m.2
  have θσ : χ (𝒯.frame.θ 𝒯.frame.σ) = (χ 𝒯.σ)⁻¹ := eq_inv_of_mul_eq_one_right (Units.ext ((h.conj 𝒯.σ).trans (by
    simp [LayerAuxiliary.eps_eq_one_of_toGQ_eq_one 𝒯.σ_mem.1, h.real _ (LayerAuxiliary.N_Ω 𝒯.σ_mem)])))
  have nσ : ↑(𝒯.frame.θ 𝒯.frame.σ) ∈ Y.N := LayerAuxiliary.N_θ 𝒯.σ_mem
  have un : IsUnit ((χ 𝒯.σ : R) - ↑(χ 𝒯.σ)⁻¹) := by simpa [sub_mul, sq] using (hσ 2 two_pos).mul (χ 𝒯.σ)⁻¹.isUnit
  have l0 : ∀ i, 𝒯.l i L.isConj.φ = 0 := fun i => (𝒯.anti_l i).sq (𝒯.coord i).hom (y := D.g₀) (by simp) rfl
  obtain ⟨o, ℓ, l⟩ := LayerAuxiliary.rep_line L hf (φ := L.isConj.φ) ⟨1, one_mem _, 1, one_mem _, by simp⟩
  have uφ : U L.isConj.φ = Y.rep L f L.isConj.φ := by simp [u, h.triv _ o l0]
  rw [← uφ] at l
  obtain ⟨e, e1, e2⟩ := l.exists_fixed
  refine ⟨_, ℓ, e, l, e2, rfl, fun g m => LayerAuxiliary.eps_eq_one_of_toGQ_eq_one m.1.1,
    ⟨fun g m => by simp [uN g m.1, cH g m], uN _ 𝒯.σ_mem, by rw [uN _ nσ, θσ], by simp, un, ?_⟩,
    ⟨fun g m => by simp [tN g m.1, cH g m], tN _ 𝒯.σ_mem, by rw [tN _ nσ, θσ, inv_inv], by simp, by simpa using un.neg, ?_⟩,
    hσ, e1, by simpa using l.vecMul_φ, ?_, fun x m => ?_⟩
  · exact Submodule.eq_top_iff'.2 (LayerAuxiliary.rep_span L hf _ fun g _ =>
      (Submodule.smul_mem_iff' _ (χ g)).1 (Submodule.subset_span ⟨g, u g⟩))
  · refine Submodule.eq_top_iff'.2 fun A => LayerAuxiliary.rep_span L hf
      ((Submodule.span R (Set.range (U.tate ℤ_[p]))).comap (transposeLinearEquiv _ _ R R).toLinearMap) (fun g _ => ?_) Aᵀ
    refine (Submodule.smul_mem_iff' _ (epsChar _ ℤ_[p] R g⁻¹ * χ g)).1 (Submodule.mem_comap.2 (Submodule.subset_span ⟨g⁻¹, ?_⟩))
    rw [MatRep.tate_apply, inv_inv, u, mul_smul]; rfl
  · rw [MatRep.tate_apply, epsChar_eq_one (by simp [D.eps_g₀]), Units.val_one, one_smul, vecMul_transpose]
    conv_lhs => rw [← e2, mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, one_mulVec]
  have st : Steady fun g i => 𝒯.l i g := fun g => eventually_eq (continuous_pi fun i => (𝒯.coord i).hom.2.1).continuousAt
  filter_upwards [near_std, near_le_fresh (fresh_notMem 𝒯.modulus.level.finite), st.near (x * L.isConj.φ),
    near_φ.eventually (LayerAuxiliary.eventually_N Y.toFam _)] with q s fr z n
  have n : q.φ * (D.g₀ * D.g₀)⁻¹ ∈ Y.N := by simpa [mul_assoc] using Y.N.mul_mem n m.1
  have hq : q ∈ 𝒯.Lines := ⟨s, by simpa using fr 1, fun i => by
    rw [congrFun z i, (𝒯.coord i).hom.1, l0, add_zero]
    exact congrArg (fun v : Multiplicative (Fin 𝒯.k → ℤ_[p]) => v.toAdd i)
      (Abelianization.commutator_subset_ker 𝒯.π.toMonoidHom m.2),
    1, one_mem _, _, n, by group⟩
  refine ⟨hq, ?_⟩
  rw [u, (h.line hf hq).1, Units.val_one, one_smul, uφ, ← inv_mul_cancel_right (inK _ q.φ) L.isConj.φ, map_mul,
    LayerAuxiliary.rep_N L hf (by rw [inK_of_mem s.isFrob.1]; exact n), one_mul]

end Torus
end ArtinSoluble.D
