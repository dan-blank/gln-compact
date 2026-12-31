import ArtinConjecture.AllFields.Assembly.NullHomotopy.Defs
import ForMathlib.Compatibility.Lemmas
noncomputable section
open CategoryTheory MonoidalCategory groupHomology
namespace ArtinAllFields.Top.HomotopyCayleyHamilton
variable {Λ Γ : Type} [CommRing Λ] [Group Γ]

section
variable {X Y : ChainComplex (ModuleCat.{0} Λ) ℕ} {k : ℕ}

theorem exists_cycle (x : X.X k) (h : X.d k (k - 1) x = 0) : ∃ z, X.iCycles k z = x :=
  (ShortComplex.moduleCat_exact_iff _).1 (ShortComplex.exact_of_f_is_kernel (.mk _ _ (X.iCycles_d k (k - 1)))
    (X.cyclesIsKernel k (k - 1) (by cases k <;> simp))) x h

theorem exists_boundary (z : X.cycles k) (h : X.homologyπ k z = 0) : ∃ y, X.d (k + 1) k y = X.iCycles k z := by
  obtain ⟨y, rfl⟩ := (ShortComplex.moduleCat_exact_iff _).1 (ShortComplex.exact_of_g_is_cokernel
    (.mk _ _ (X.toCycles_comp_homologyπ (k + 1) k)) (X.homologyIsCokernel (k + 1) k (by simp))) z h
  exact ⟨y, congr($(X.toCycles_i (k + 1) k) y).symm⟩

theorem homologyMap_eq_zero_of_isNullHomotopicInDegree {φ : X ⟶ Y} (h : IsNullHomotopicInDegree φ k) : HomologicalComplex.homologyMap φ k = 0 := by
  obtain ⟨h, h', e⟩ := h
  have : HomologicalComplex.cyclesMap φ k = X.iCycles k ≫ h' ≫ Y.toCycles (k + 1) k := by
    rw [← cancel_mono (Y.iCycles k)]; simp [e]
  rw [← cancel_epi (X.homologyπ k)]
  simp [this]

end

variable {P P' P'' : Rep.{0} Λ Γ} {V : Type} [AddCommGroup V] [Module Λ V]

def dd (ρ : Representation Λ Γ V) (i j : ℕ) : ((Fin i → Γ) →₀ V) →ₗ[Λ] (Fin j → Γ) →₀ V := ((inhomogeneousChains (Rep.of ρ)).d i j).hom

def cm (φ : P ⟶ P') (i : ℕ) : ((Fin i → Γ) →₀ P.V) →ₗ[Λ] (Fin i → Γ) →₀ P'.V := Finsupp.mapRange.linearMap φ.hom.toLinearMap

theorem cm_eq (φ : P ⟶ P') (i x) : (((chainsFunctor Λ Γ).map φ).f i).hom x = cm φ i x :=
  LinearMap.congr_fun (chainsMap_id_f_hom_eq_mapRange i φ) x

theorem groupBoundary_single (ρ : Representation Λ Γ V) (n g a) : dd ρ (n + 1) n (.single g a) = .single (fun i => g i.succ) (ρ (g 0)⁻¹ a) +
    ∑ j : Fin (n + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) • .single (Fin.contractNth j (· * ·) g) a := by
  unfold dd
  rw [inhomogeneousChains.d_def]
  refine (inhomogeneousChains.d_single (A := Rep.of ρ) n g a).trans ?_
  simp only [← Int.cast_smul_eq_zsmul Λ, Int.cast_pow, Int.cast_neg, Int.cast_one]

theorem dd_eq_zero_of_ne (ρ : Representation Λ Γ V) {i j : ℕ} (h : j + 1 ≠ i) : dd ρ i j = 0 :=
  congrArg ModuleCat.Hom.hom ((inhomogeneousChains (Rep.of ρ)).shape i j h)

theorem groupBoundary_congr {B : Type} [CommRing B] [Module B V] {ρ : Representation B Γ V} {ρ' : Representation Λ Γ V}
    (hρ : ∀ γ v, ρ' γ v = ρ γ v) (i j x) : dd ρ' i j x = dd ρ i j x := by
  obtain rfl | h := eq_or_ne (j + 1) i
  · induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single g a => rw [groupBoundary_single, groupBoundary_single, hρ]
  · simp [dd_eq_zero_of_ne _ h]

theorem null_iff {φ : P ⟶ P'} {k : ℕ} : Null φ k ↔ ∃ (h : ((Fin (k - 1) → Γ) →₀ P.V) →ₗ[Λ] (Fin k → Γ) →₀ P'.V)
    (h' : ((Fin k → Γ) →₀ P.V) →ₗ[Λ] (Fin (k + 1) → Γ) →₀ P'.V), ∀ x, cm φ k x = h (dd P.ρ k (k - 1) x) + dd P'.ρ (k + 1) k (h' x) :=
  ⟨fun ⟨h, h', e⟩ => ⟨h.hom, h'.hom, fun x => (cm_eq φ k x).symm.trans (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom e) x)⟩,
    fun ⟨h, h', e⟩ => ⟨ModuleCat.ofHom h, ModuleCat.ofHom h', ModuleCat.hom_ext (LinearMap.ext fun x => (cm_eq φ k x).trans (e x))⟩⟩

variable (P) (M : Type) [AddCommGroup M] [Module Λ M]

variable {P M}

end ArtinAllFields.Top.HomotopyCayleyHamilton
