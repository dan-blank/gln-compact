import Functoriality.SmallRank.PadicGroups.BernsteinBlocks.LeviSubgroups
import Functoriality.SmallRank.Assembly.AutomorphicComparison.LocalStatement
import Functoriality.SmallRank.PadicGroups.JacquetModules.GenericSupport
import Functoriality.SmallRank.AutomorphicForms.SymplecticTransfer.WhittakerHeredity
import Functoriality.SmallRank.PadicGroups.SymplecticLocalCoefficients.WhittakerFunctional
import Functoriality.SmallRank.LFunctions.LocalRankinSelberg.QuotientIntegral
import Functoriality.SmallRank.PadicGroups.Decompositions.GindikinKarpelevichPositivity
import Functoriality.SmallRank.PadicGroups.IntertwiningOperators.WhittakerCompatibility
import Functoriality.SmallRank.PadicGroups.WhittakerAsymptotics.Symplectic
import Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.CompactIntegration
import Functoriality.SmallRank.PadicGroups.IntertwiningOperators.MajorantBound
import Functoriality.SmallRank.PadicGroups.SmoothRepresentations.SurjectivitySpectrum
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
open scoped Pointwise NNReal ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.WeakCasselmanCriterion
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.Jac.JD LocalHarmonicAnalysis.SquareIntegrableExponents
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (D : JD v ι G) {μ ν x κ : ι → ℤ} {m : ℕ}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G V} {z : ℂ} (w : ι → ι → ℝ)
open Classical in
def NegModulusExponent (κ x : ι → ℤ) : ℝ := ∑ a, ∑ b, if D.r a b ∧ κ b < κ a then w a b * (x a - x b) else 0
theorem Sw_neg_neg_of_symm (hw : ∀ a b, w a b = w b a) : NegModulusExponent D w (-x) (-x) = NegModulusExponent D w x x := by
  classical
  rw [NegModulusExponent, NegModulusExponent, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have : D.r b a ↔ D.r a b := ⟨D.r.symm, D.r.symm⟩
  simp only [this, Pi.neg_apply, neg_lt_neg_iff, hw b a]
  split_ifs <;> simp; left; ring
variable [MeasurableSpace G] [BorelSpace G]
end LocalHarmonicAnalysis.WeakCasselmanCriterion
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
open scoped Pointwise NNReal ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.WeakCasselmanCriterion
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.Jac.JD LocalHarmonicAnalysis.SquareIntegrableExponents
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (D : JD v ι G) {μ ν x κ : ι → ℤ} {m : ℕ}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G V} {z : ℂ} (w : ι → ι → ℝ)
abbrev SmallNoncentralCocharacter : Type := {e : ι → ℤ // e ∈ D.Λ ∧ ¬ D.Cen e ∧ e ∈ Set.Icc (fun _ => -1) fun _ => 1}
instance : Fintype (SmallNoncentralCocharacter D) := @Fintype.ofFinite _ ((Set.finite_Icc _ _).subset fun _ h => h.2.2).to_subtype
def cf (x : ι → ℤ) : ℝ≥0 := ⟨qv v ^ (-NegModulusExponent D w x x), (Real.rpow_pos_of_pos (residueCard_pos₃ v) _).le⟩
def CartanDoubleCoset (μ : ι → ℤ) : Set G := (D.K : Set G) * {D.t μ} * (D.K : Set G)
variable [MeasurableSpace G] [BorelSpace G]
def CartanCosetVolumeBound (ν : Measure G) : Prop := ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ μ ∈ D.Λ, ν (CartanDoubleCoset D μ) ≤ C * ((cf D w μ)⁻¹ : ℝ≥0)
theorem CartanCosetVolumeBound.inv (hw : ∀ a b, w a b = w b a) {ν : Measure G} (h : CartanCosetVolumeBound D w ν) : CartanCosetVolumeBound D w ν.inv :=
  let ⟨C, a, b⟩ := h; ⟨C, a, fun μ h => by
    have := b _ (neg_mem h)
    rw [show cf D w (-μ) = cf D w μ by simp only [cf, Sw_neg_neg_of_symm D w hw]] at this
    rwa [Measure.inv_apply, show (CartanDoubleCoset D μ)⁻¹ = CartanDoubleCoset D (-μ) by
      rw [CartanDoubleCoset, CartanDoubleCoset, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_coe_set, Set.inv_singleton, D.t_neg h, mul_assoc]]⟩
end LocalHarmonicAnalysis.WeakCasselmanCriterion
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficient
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.FourierJacobiUniqueness
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {m n : ℕ}
def eG (m n : ℕ) (i : Fin m) : SymplecticIndex₂ (m + n) := .inl (i.castAdd n)
def eS (m n : ℕ) : SymplecticIndex₂ n → SymplecticIndex₂ (m + n) := Sum.map (Fin.natAdd m) (Fin.natAdd m)
theorem lev_lamQ_one_eG : G4.Lev (maximalParabolicCocharacter m n) 1 (eG m n) := ⟨fun a b e => by simpa [eG] using e, fun a => by
  rcases a with a | a <;> induction a using Fin.addCases <;> simp [wtL, maximalParabolicCocharacter, eG, Fin.ext_iff]
  omega⟩
theorem levi_neg_one_swap : G4.Lev (maximalParabolicCocharacter m n) (-1) (fun i => (eG m n i).swap) := ⟨fun a b e => by simpa [eG] using e, fun a => by
  rcases a with a | a <;> induction a using Fin.addCases <;> simp [wtL, maximalParabolicCocharacter, eG, Fin.ext_iff]
  omega⟩
theorem lev_lamQ_zero_eS : G4.Lev (maximalParabolicCocharacter m n) 0 (eS m n) := ⟨Sum.map_injective.2 ⟨Fin.natAdd_injective _ _, Fin.natAdd_injective _ _⟩,
  fun a => by
  rcases a with a | a <;> induction a using Fin.addCases <;> simp [wtL, maximalParabolicCocharacter, eS, Fin.ext_iff] <;> omega⟩
abbrev SymplecticParabolicOfBlocks (v : Pl F) (m n : ℕ) := parabolicSp v (maximalParabolicCocharacter m n)
def pa : SymplecticParabolicOfBlocks v m n →* GLv (Fin m) v := MonoidHom.mk' (fun p => ⟨p.1.val.submatrix (eG m n) (eG m n),
  (p.1⁻¹).val.submatrix (eG m n) (eG m n), lev_lamQ_one_eG.inv p.2, mul_eq_one_comm.1 (lev_lamQ_one_eG.inv p.2)⟩)
  fun p q => Units.ext (lev_lamQ_one_eG.mul p.2 q.2)
def ph : SymplecticParabolicOfBlocks v m n →* Sp n (Fv F v) := MonoidHom.mk' (fun p => ⟨p.1.val.submatrix (eS m n) (eS m n),
  SymplecticGroup.mem_iff.2 (by
    have h := lev_lamQ_zero_eS.inv p.2
    rw [show (p.1⁻¹).val.submatrix (eS m n) (eS m n) =
        -(J _ _ * (p.1.val.submatrix (eS m n) (eS m n))ᵀ * J _ _) from Matrix.ext fun a b => by
      rw [submatrix_apply, symplectic_inv_apply]
      rcases a with a | a <;> rcases b with b | b <;> simp [eS, Matrix.J, Matrix.mul_apply, sg, Matrix.one_apply]] at h
    simpa [Matrix.mul_assoc, J_squared] using congrArg (· * J (Fin n) (Fv F v)) h)⟩)
  fun p q => Subtype.ext (lev_lamQ_zero_eS.mul p.2 q.2)
variable {a a' : GLv (Fin m) v} {h h' : Sp n (Fv F v)} {l l' : Sp (m + n) (Fv F v)}
theorem lev_iff : AutomorphicRepresentationsGL.Sp.Lev a h l ↔ ∃ k : l ∈ MaximalParabolicLevi v m n, pa ⟨l, leviSp_le _ k⟩ = a ∧ ph ⟨l, leviSp_le _ k⟩ = h :=
  ⟨fun k => ⟨k.1, Units.ext (Matrix.ext k.2.1), Subtype.ext (Matrix.ext k.2.2)⟩, fun ⟨k, e, e'⟩ =>
    ⟨k, fun i j => e ▸ rfl, fun i j => e' ▸ rfl⟩⟩
theorem lev_mul (k : AutomorphicRepresentationsGL.Sp.Lev a h l) (k' : AutomorphicRepresentationsGL.Sp.Lev a' h' l') : AutomorphicRepresentationsGL.Sp.Lev (a * a') (h * h') (l * l') := by
  obtain ⟨s, rfl, rfl⟩ := lev_iff.1 k
  obtain ⟨s', rfl, rfl⟩ := lev_iff.1 k'
  exact lev_iff.2 ⟨mul_mem s s', by rw [← map_mul]; rfl, by rw [← map_mul]; rfl⟩
theorem lev_inv (k : AutomorphicRepresentationsGL.Sp.Lev a h l) : AutomorphicRepresentationsGL.Sp.Lev a⁻¹ h⁻¹ l⁻¹ := by
  obtain ⟨s, rfl, rfl⟩ := lev_iff.1 k
  exact lev_iff.2 ⟨inv_mem s, by rw [← map_inv]; rfl, by rw [← map_inv]; rfl⟩
theorem lev_m (k : AutomorphicRepresentationsGL.Sp.Lev a h l) (i j) : l.val (eG m n i).swap (eG m n j).swap = (a⁻¹).val j i := by
  rw [← (lev_inv k).2.1, symplectic_inv_apply]; simp [sg, eG]
theorem lev_uniq (k : AutomorphicRepresentationsGL.Sp.Lev a h l) (k' : AutomorphicRepresentationsGL.Sp.Lev a h l') : l = l' := Subtype.ext (Matrix.ext fun x y => by
  by_cases e : wq m n x = wq m n y
  · have := neg_one_le_wq_and_wq_le_one x
    rcases (by omega : wq m n x = 1 ∨ wq m n x = 0 ∨ wq m n x = -1) with c | c | c
    · obtain ⟨i, rfl⟩ := (lev_lamQ_one_eG.2 x).1 c
      obtain ⟨j, rfl⟩ := (lev_lamQ_one_eG.2 y).1 (e.symm.trans c)
      exact (k.2.1 i j).trans (k'.2.1 i j).symm
    · obtain ⟨i, rfl⟩ := (lev_lamQ_zero_eS.2 x).1 c
      obtain ⟨j, rfl⟩ := (lev_lamQ_zero_eS.2 y).1 (e.symm.trans c)
      exact (k.2.2 i j).trans (k'.2.2 i j).symm
    · obtain ⟨i, rfl⟩ := (levi_neg_one_swap.2 x).1 c
      obtain ⟨j, rfl⟩ := (levi_neg_one_swap.2 y).1 (e.symm.trans c)
      exact (lev_m k i j).trans (lev_m k' i j).symm
  · rw [mem_leviSp.1 k.1 x y e, mem_leviSp.1 k'.1 x y e])
variable (n) in
def iG (a : GLv (Fin m) v) : Sp (m + n) (Fv F v) := mS (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb (Nat.le_add_right m n) a)
variable (m) in
def iS (h : Sp n (Fv F v)) : Sp (m + n) (Fv F v) := AutomorphicRepresentationsGL.Sp.symplecticBlockEmbedding (Fin.natAddOrderEmb m) h
theorem lev_one_iG : AutomorphicRepresentationsGL.Sp.Lev a 1 (iG n a) := by
  refine ⟨mem_leviSp.2 ?_, fun i j => ?_, ?_⟩
  · rintro (x | x) (y | y) e <;> simp only [iG, mS, ← map_inv, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, transpose_apply, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, Matrix.zero_apply] <;>
      rw [dif_neg (fun c => by simp [wtL, maximalParabolicCocharacter, c] at e), one_apply_ne (by rintro rfl; simp at e)]
  · simp [iG, mS, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply]
  · rintro (x | x) (y | y) <;> simp [iG, mS, ← map_inv, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_val, LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix_apply, one_apply, eq_comm]
theorem lev_iS : AutomorphicRepresentationsGL.Sp.Lev 1 h (iS m h) := by
  refine ⟨mem_leviSp.2 (AutomorphicRepresentationsGL.Sp.jSp_zero (by simp) fun i j k => absurd
    (((lev_lamQ_zero_eS.2 _).2 ⟨i, rfl⟩).trans ((lev_lamQ_zero_eS.2 _).2 ⟨j, rfl⟩).symm) k), fun i j => ?_, fun i j => AutomorphicRepresentationsGL.Lt.blockExtension_apply_embedding _ _ i j⟩
  rw [iS, AutomorphicRepresentationsGL.Sp.jSp_out _ (by rintro ⟨x, e⟩; simp [Fin.ext_iff] at e; omega)]
  simp [one_apply]
def lv (a : GLv (Fin m) v) (h : Sp n (Fv F v)) : Sp (m + n) (Fv F v) := iG n a * iS m h
theorem isLevi_leviElement (a : GLv (Fin m) v) (h : Sp n (Fv F v)) : AutomorphicRepresentationsGL.Sp.Lev a h (lv a h) := by
  simpa [lv] using lev_mul (lev_one_iG (a := a)) (lev_iS (h := h))
theorem det_pos (a : GLv (Fin m) v) : 0 < ‖a.val.det‖ := norm_pos_iff.2 ((isUnit_iff_isUnit_det _).1 a.isUnit).ne_zero
instance : (dN v m n).IsHaarMeasure := (explicit_unipotentHaarMeasure_holds F v m n).1
end LocalCoefficients.SymplecticLocalCoefficient
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficient
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.FourierJacobiUniqueness
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {m n : ℕ}
open Polynomial LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.MirabolicRankinSelberg
variable {ψ : AddChar (Fv F v) Circle} {σ : Rp (GLv (Fin m) v)} {𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)}
def HasEntriesBoundedByPow {ι κ : Type} (N : ℕ) (g : Matrix ι κ (Fv F v)) : Prop := ∀ i j, ‖g i j‖ ≤ qv v ^ N
theorem HasEntriesBoundedByPow.mul {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {N N'} {g : Matrix ι κ (Fv F v)} {h : Matrix κ μ (Fv F v)} (a : HasEntriesBoundedByPow N g)
    (b : HasEntriesBoundedByPow N' h) : HasEntriesBoundedByPow (N + N') (g * h) := fun i j => by
  rw [pow_add]; exact norm_mul_entry_le_nonarchimedean (pow_pos (residueCard_pos₃ v) _).le (pow_pos (residueCard_pos₃ v) _).le a b i j
theorem HasEntriesBoundedByPow.mono {ι κ : Type} {N N'} {g : Matrix ι κ (Fv F v)} (a : HasEntriesBoundedByPow N g) (l : N ≤ N') : HasEntriesBoundedByPow N' g := fun i j =>
  (a i j).trans (pow_le_pow_right₀ (one_lt_residueCard₇ v).le l)
theorem HasEntriesBoundedByPow.inv {k N} {g : Sp k (Fv F v)} (a : HasEntriesBoundedByPow N g.val) : HasEntriesBoundedByPow N (g⁻¹).val := fun i j => by
  rw [symplectic_inv_apply]; rcases i with i | i <;> rcases j with j | j <;> simpa [G1.sg] using a _ _
end LocalCoefficients.SymplecticLocalCoefficient
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficient
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.FourierJacobiUniqueness
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {m n : ℕ}
variable {ψ : AddChar (Fv F v) Circle} {σ : Rp (GLv (Fin m) v)} {𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)}
  {f : Sp (m + n) (Fv F v) → ℂ} {p u k w : Sp (m + n) (Fv F v)} {z : ℂ}
variable (ψ σ 𝒲) in
abbrev ProductWhittakerSpan := Submodule.span ℂ
  {W : GLv (Fin m) v × Sp n (Fv F v) → ℂ | ∃ W₁ ∈ Wh σ ψ⁻¹, ∃ W₂ ∈ 𝒲, W = fun p => W₁ p.1 * W₂ p.2}
theorem w1 (i) : wq m n (ω m n (eG m n i)) = -1 := by rw [wq_omega_eq_neg]; exact congrArg _ ((lev_lamQ_one_eG.2 _).2 ⟨i, rfl⟩)
end LocalCoefficients.SymplecticLocalCoefficient
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficient
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.FourierJacobiUniqueness
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {m n : ℕ}
variable {ψ : AddChar (Fv F v) Circle} {σ : Rp (GLv (Fin m) v)} {𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)}
  {f : Sp (m + n) (Fv F v) → ℂ} {l w : Sp (m + n) (Fv F v)} {z : ℂ}
theorem slices {𝒱 : Submodule ℂ (GLv (Fin m) v → ℂ)} (e : (𝒱 : Set _) = Wh σ ψ⁻¹) {W} (hW : W ∈ ProductWhittakerSpan ψ σ 𝒲) :
    (∀ h, (fun a => W (a, h)) ∈ 𝒱) ∧ ∀ a, (fun h => W (a, h)) ∈ 𝒲 := by
  induction hW using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨W, h, W', h', rfl⟩ := hx
    exact ⟨fun y => by
      convert 𝒱.smul_mem (W' y) (show W ∈ (𝒱 : Set _) from e ▸ h) using 1; exact funext fun _ => mul_comm _ _,
      fun a => 𝒲.smul_mem (W a) h'⟩
  | zero => exact ⟨fun _ => zero_mem _, fun _ => zero_mem _⟩
  | add x y _ _ c c' => exact ⟨fun h => add_mem (c.1 h) (c'.1 h), fun h => add_mem (c.2 h) (c'.2 h)⟩
  | smul r x _ c => exact ⟨fun h => 𝒱.smul_mem r (c.1 h), fun h => 𝒲.smul_mem r (c.2 h)⟩
theorem norm_det_cpow_ne_zero₂ (a : GLv (Fin m) v) (z : ℂ) : (‖a.val.det‖ : ℂ) ^ z ≠ 0 := by simp [(det_pos a).ne']
def GG (z : ℂ) (f : Sp (m + n) (Fv F v) → ℂ) (g : Sp (m + n) (Fv F v)) (u : MaximalParabolicRadical₂ v m n) (a : GLv (Fin m) v)
    (h : Sp n (Fv F v)) : ℂ := ((‖a.val.det‖ : ℂ) ^ z)⁻¹ * f (lv a h * ((w0 v m n)⁻¹ * u.1 * g))
theorem sl {𝒱 : Submodule ℂ (GLv (Fin m) v → ℂ)} (e : (𝒱 : Set _) = Wh σ ψ⁻¹) (hf : f ∈ Sec ψ σ 𝒲 1 z) (g u) :
    (∀ h, (fun a => GG z f g u a h) ∈ 𝒱) ∧ ∀ a, GG z f g u a ∈ 𝒲 := by
  obtain ⟨W, a, b⟩ := hf.2.2 ((w0 v m n)⁻¹ * u.1 * g)
  have : GG z f g u = fun a h => W (a, h) := funext₂ fun a h => by
    rw [GG, inv_mul_eq_iff_eq_mul₀ (norm_det_cpow_ne_zero₂ a z), ← b a h _ (isLevi_leviElement a h)]; simp
  rw [this]; exact slices e a
end LocalCoefficients.SymplecticLocalCoefficient
end
end
