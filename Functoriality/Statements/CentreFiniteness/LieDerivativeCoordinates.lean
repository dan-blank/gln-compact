import Functoriality.Statements.CentreFiniteness.AnalyticDefs
section
open NumberField Matrix MvPolynomial
open scoped ContDiff Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.Z.L
open AutomorphicRepresentation
section gen
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A] [NormedAlgebra ℚ A] [CompleteSpace A] {n : ℕ}

set_option backward.isDefEq.respectTransparency false in
open scoped Matrix.Norms.Operator in
theorem curve_deriv (h Y : Matrix (Fin n) (Fin n) A) :
    HasDerivAt (fun t : ℝ => (fun a b => (h * NormedSpace.exp (t • Y)) a b : Fin n → Fin n → A))
      (fun a b => (h * Y) a b) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => h * NormedSpace.exp (t • Y)) (h * Y) 0 := by
    have := (hasDerivAt_exp_smul_const (𝕂 := ℝ) Y (0 : ℝ)).const_mul h
    simpa using this
  let ι : Matrix (Fin n) (Fin n) A →L[ℝ] (Fin n → Fin n → A) :=
    ⟨⟨⟨fun M a b => M a b, fun _ _ => rfl⟩, fun _ _ => rfl⟩, continuous_id⟩
  exact ι.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1

theorem isOpen_units : IsOpen {x : Fin n → Fin n → A | IsUnit (Matrix.of x).det} := by
  have hc : Continuous fun x : Fin n → Fin n → A => (Matrix.of x).det :=
    Continuous.matrix_det (continuous_id)
  exact (Units.isOpen.preimage hc)
end gen
section an
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
abbrev U (Y : InfiniteAdeleMatrix F n) (t : ℝ) : GL (Fin n) (InfiniteAdeleSpace F) := (Matrix.isUnit_exp (t • Y)).unit

theorem mem_units (h : GL (Fin n) (InfiniteAdeleSpace F)) : h.val ∈ {x : Fin n → Fin n → InfiniteAdeleSpace F | IsUnit (Matrix.of x).det} :=
  (Matrix.isUnit_iff_isUnit_det _).1 h.isUnit

theorem hasDerivAt_lieDeriv_coordinates (f : AdelicFunction F n) (g : RamanujanSelberg.G F n) (Φ : (Fin n → Fin n → InfiniteAdeleSpace F) → ℂ)
    (hΦ : ContDiffOn ℝ ∞ Φ {x | IsUnit (Matrix.of x).det})
    (hf : ∀ h : GL (Fin n) (InfiniteAdeleSpace F), f (g * jArch h) = Φ h.val) (Y : InfiniteAdeleMatrix F n) (h : GL (Fin n) (InfiniteAdeleSpace F)) :
    HasDerivAt (fun t : ℝ => f (g * jArch h * jArch (U Y t))) (fderiv ℝ Φ h.val fun a b => (h.val * Y) a b) 0 := by
  have hd : DifferentiableAt ℝ Φ h.val :=
    (hΦ.contDiffAt (isOpen_units.mem_nhds (mem_units h))).differentiableAt (by simp)
  have hc := curve_deriv h.val Y
  have e0 : (fun a b => (h.val * NormedSpace.exp ((0 : ℝ) • Y)) a b : Fin n → Fin n → InfiniteAdeleSpace F) = h.val := by
    simp
  have := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hd.hasFDerivAt hc e0.symm
  refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  show f (g * jArch h * jArch (U Y t)) = Φ _
  rw [mul_assoc, ← map_mul, hf]
  rfl
theorem D_eq {f : AdelicFunction F n} {g : RamanujanSelberg.G F n} {Φ : (Fin n → Fin n → InfiniteAdeleSpace F) → ℂ}
    (hΦ : ContDiffOn ℝ ∞ Φ {x | IsUnit (Matrix.of x).det})
    (hf : ∀ h : GL (Fin n) (InfiniteAdeleSpace F), f (g * jArch h) = Φ h.val) (Y : InfiniteAdeleMatrix F n) (h : GL (Fin n) (InfiniteAdeleSpace F)) :
    D Y f (g * jArch h) = fderiv ℝ Φ h.val fun a b => (h.val * Y) a b :=
  (hasDerivAt_lieDeriv_coordinates f g Φ hΦ hf Y h).deriv
end an
end AutomorphicRepComparison.Z.L
namespace AutomorphicRepComparison.Z
theorem zL0 : LieDerivInCoordinates := by
  intro F _ _ n
  exact ⟨L.isOpen_units, fun f g Φ hΦ hf Y h => L.D_eq hΦ hf Y h⟩
end AutomorphicRepComparison.Z
end
end
section
open NumberField Matrix MvPolynomial
open scoped ContDiff Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.Z.L
open AutomorphicRepresentation
section gen
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A] {n : ℕ}
theorem mulR_contDiff (Y : Matrix (Fin n) (Fin n) A) :
    ContDiff ℝ ∞ fun x : Fin n → Fin n → A => (fun a b => (Matrix.of x * Y) a b : Fin n → Fin n → A) := by
  refine contDiff_pi.2 fun a => contDiff_pi.2 fun b => ?_
  simp only [Matrix.mul_apply, Matrix.of_apply]
  exact ContDiff.sum fun c _ => (contDiff_apply_apply ℝ A a c).mul contDiff_const
end gen
section an
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem hd {f : AdelicFunction F n} (hf : IsSmoothAtInfinity f) (Y : InfiniteAdeleMatrix F n) (g : RamanujanSelberg.G F n) :
    HasDerivAt (fun t : ℝ => f (g * jArch (U Y t))) (D Y f g) 0 := by
  obtain ⟨Φ, p, q⟩ := hf g
  have := hasDerivAt_lieDeriv_coordinates f g Φ p q Y 1
  simp only [map_one, mul_one] at this
  exact this.differentiableAt.hasDerivAt

theorem smoothAtInfinity_lieDeriv {f : AdelicFunction F n} (hf : IsSmoothAtInfinity f) (Y : InfiniteAdeleMatrix F n) : IsSmoothAtInfinity (D Y f) := by
  intro g
  obtain ⟨Φ, p, q⟩ := hf g
  refine ⟨fun x => fderiv ℝ Φ x (fun a b => (Matrix.of x * Y) a b), ?_, fun h => D_eq p q Y h⟩
  exact (p.fderiv_of_isOpen isOpen_units (by simp)).clm_apply (mulR_contDiff Y).contDiffOn

theorem smoothAtInfinity_rightTranslate {f : AdelicFunction F n} (hf : IsSmoothAtInfinity f) (h : GL (Fin n) (InfiniteAdeleSpace F)) : IsSmoothAtInfinity (rt (jArch h) f) := by
  intro g
  obtain ⟨Φ, p, q⟩ := hf g
  refine ⟨fun x => Φ (fun a b => (Matrix.of x * h.val) a b), ?_, fun k => ?_⟩
  · refine p.comp (mulR_contDiff h.val).contDiffOn fun x hx => ?_
    show IsUnit (Matrix.of x * h.val).det
    rw [Matrix.det_mul]
    exact IsUnit.mul hx (mem_units h)
  · show f (g * jArch k * jArch h) = _
    rw [mul_assoc, ← map_mul, q]
    rfl

theorem smoothAtInfinity_smul {f : AdelicFunction F n} (hf : IsSmoothAtInfinity f) (c : ℂ) : IsSmoothAtInfinity (c • f) := by
  intro g
  obtain ⟨Φ, p, q⟩ := hf g
  exact ⟨fun x => c * Φ x, contDiffOn_const.mul p, fun h => by simp only [Pi.smul_apply, q, smul_eq_mul]⟩

theorem D_add {f f' : AdelicFunction F n} (hf : IsSmoothAtInfinity f) (hf' : IsSmoothAtInfinity f') (Y : InfiniteAdeleMatrix F n) (g : RamanujanSelberg.G F n) :
    D Y (f + f') g = D Y f g + D Y f' g :=
  (hd (smoothAtInfinity_add hf hf') Y g).unique ((hd hf Y g).add (hd hf' Y g))

theorem D_smul {f : AdelicFunction F n} (hf : IsSmoothAtInfinity f) (c : ℂ) (Y : InfiniteAdeleMatrix F n) (g : RamanujanSelberg.G F n) :
    D Y (c • f) g = c * D Y f g :=
  (hd (smoothAtInfinity_smul hf c) Y g).unique ((hd hf Y g).const_mul c)

theorem D_lin {f : AdelicFunction F n} (hf : IsSmoothAtInfinity f) (g : RamanujanSelberg.G F n) : ∃ T : (Fin n → Fin n → InfiniteAdeleSpace F) →L[ℝ] ℂ,
    ∀ Y : InfiniteAdeleMatrix F n, D Y f g = T fun a b => Y a b := by
  obtain ⟨Φ, p, q⟩ := hf g
  refine ⟨fderiv ℝ Φ (1 : GL (Fin n) (InfiniteAdeleSpace F)).val, fun Y => ?_⟩
  have := D_eq p q Y 1
  simpa only [map_one, mul_one, Units.val_one, Matrix.one_mul] using this

theorem D_addY {f : AdelicFunction F n} (hf : IsSmoothAtInfinity f) (Y Y' : InfiniteAdeleMatrix F n) (g : RamanujanSelberg.G F n) :
    D (Y + Y') f g = D Y f g + D Y' f g := by
  obtain ⟨T, hT⟩ := D_lin hf g
  rw [hT, hT, hT, ← map_add]
  rfl

theorem lieDeriv_smul_direction {f : AdelicFunction F n} (hf : IsSmoothAtInfinity f) (r : ℝ) (Y : InfiniteAdeleMatrix F n) (g : RamanujanSelberg.G F n) :
    D (r • Y) f g = r • D Y f g := by
  obtain ⟨T, hT⟩ := D_lin hf g
  rw [hT, hT, ← map_smul]
  rfl

end an
end AutomorphicRepComparison.Z.L
end
end
section
open NumberField Matrix MvPolynomial
open scoped ContDiff Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.Z.L
open AutomorphicRepresentation
section an
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
theorem map_emb_of' {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (ι : A →ₙ+* B) (f : B →+* C) (p : A →+* C)
    (h : ∀ x, f (ι x) = p x) (g : GL (Fin n) A) :
    Matrix.GeneralLinearGroup.map f (RamanujanSelberg.emb ι g) = Matrix.GeneralLinearGroup.map p g := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  show f ((1 + (g.val - 1).map ι) i j) = p (g.val i j)
  by_cases c : i = j <;> simp [c, h]

def pr : RamanujanSelberg.G F n →* GL (Fin n) (InfiniteAdeleSpace F) :=
  Matrix.GeneralLinearGroup.map ((InfiniteAdeleRing.ringEquiv_mixedSpace F).toRingHom.comp (RingHom.fst _ _))

theorem proj_archimedeanInclusion (h : GL (Fin n) (InfiniteAdeleSpace F)) : pr (jArch h) = h := by
  refine (map_emb_of' _ _ (RingHom.id _) (fun x => ?_) h).trans ?_
  · exact (InfiniteAdeleRing.ringEquiv_mixedSpace F).apply_symm_apply x
  · exact Units.ext (Matrix.ext fun i j => rfl)

end an
end AutomorphicRepComparison.Z.L
end
end
