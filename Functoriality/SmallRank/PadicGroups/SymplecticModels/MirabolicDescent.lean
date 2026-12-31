import Functoriality.SmallRank.PadicGroups.SymplecticModels.LeviGelfandKazhdan
import Functoriality.SmallRank.LFunctions.LocalRankinSelberg.MirabolicEmbeddings
open NumberField IsDedekindDomain Matrix Filter Topology Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.FourierJacobiUniqueness
open SymplecticTransfer AdelicSymplecticBasics WeilRepresentationPresentation SymplecticTransfer.LB Jac MirabolicRankinSelberg
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n k : ℕ} {ψ : AddChar (Fv F v) Circle} {c : ℤ}
  {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
def LF (z : Module.End ℂ V) (A : Submodule ℂ V) : Prop := (∀ x ∈ A, z x ∈ A) ∧
  ∃ Q : ℕ → ℂ[X], (∀ m, (Q m).Monic) ∧ ∀ y, ∃ m, aeval z (Q m) y ∈ A
theorem pairing_bilinear_eq_zero_of_LF {z : Module.End ℂ V} {z' : Module.End ℂ V'} {A A'} (h : LF z A) (h' : LF z' A') :
    ∃ S : Set ℂ, S.Countable ∧ ∀ a ∉ S, ∀ B : V →ₗ[ℂ] V' →ₗ[ℂ] ℂ, (∀ x ∈ A, ∀ y', B x y' = 0) →
      (∀ x ∈ A', ∀ y, B y x = 0) → (∀ y y', B (z y) (z' y') = a * B y y') → ∀ y y', B y y' = 0 := by
  obtain ⟨s, Q, q, H⟩ := h
  obtain ⟨s', Q', q', H'⟩ := h'
  choose R r hR using fun m : ℕ × ℕ => pair_poly (q m.1) (q' m.2)
  refine ⟨⋃ m, {a | (R m).IsRoot a}, Set.countable_iUnion fun m => (finite_setOf_isRoot (r m).ne_zero).countable,
    fun a ha B k k' e y y' => ?_⟩
  obtain ⟨m, hm⟩ := H y
  obtain ⟨m', hm'⟩ := H' y'
  have st : ∀ x ∈ A.comap (aeval z (Q m)), z x ∈ A.comap (aeval z (Q m)) := fun x hx => by
    rw [Submodule.mem_comap, ← map_aeval_of_intertwining z (a := z) fun _ => rfl]; exact s _ hx
  have st' : ∀ x ∈ A'.comap (aeval z' (Q' m')), z' x ∈ A'.comap (aeval z' (Q' m')) := fun x hx => by
    rw [Submodule.mem_comap, ← map_aeval_of_intertwining z' (a := z') fun _ => rfl]; exact s' _ hx
  have := hR (m, m') _ _ ℂ (B.domRestrict₁₂ _ _) (z.restrict st) (z'.restrict st') (algebraMap _ _ a)
    (fun x x' => k _ (by
      rw [map_aeval_of_intertwining (Submodule.subtype _) (a := z.restrict st) (b := z) (fun _ => rfl) _ x]
      exact x.2) _)
    (fun x x' => k' _ (by
      rw [map_aeval_of_intertwining (Submodule.subtype _) (a := z'.restrict st') (b := z') (fun _ => rfl) _ x']
      exact x'.2) _) (fun x x' => e _ _) ⟨y, hm⟩ ⟨y', hm'⟩
  rw [aeval_algebraMap_apply, coe_aeval_eq_eval] at this
  exact (mul_eq_zero.1 this).resolve_left fun c => ha (Set.mem_iUnion.2 ⟨_, c⟩)
abbrev E2 := Fin 2 → ℂ
def sca (θ : (Fv F v)ˣ →* ℂ) : (Fv F v)ˣ →* Module.End ℂ E2 := (algebraMap ℂ _).toMonoidHom.comp θ
theorem sca_apply (θ : (Fv F v)ˣ →* ℂ) (t x) : sca θ t x = θ t • x := rfl
def nrm (v : Pl F) : (Fv F v)ˣ →* ℂ where
  toFun t := (‖t.val‖ : ℝ)
  map_one' := by simp
  map_mul' a b := by simp
theorem sc_scalarAction (θ : (Fv F v)ˣ →* ℂ) : sc (sca θ) = sca (nrm v * θ) :=
  MonoidHom.ext fun t => LinearMap.ext fun x => (mul_smul (nrm v t) (θ t) x).symm
theorem det_one (k : ℕ) : GeneralLinearGroup.det (tμ k v fun _ => 1) = unif v ^ k :=
  Units.ext (by rw [GeneralLinearGroup.val_det_apply, tμ_det]; simp [← zpow_natCast])
theorem exists_countable_character_values_notMem {S S' : Set ℂ} (h : S.Countable) (h' : S'.Countable) (k : ℕ) : ∃ T : Set ℂ, T.Countable ∧
    ∀ θ : (Fv F v)ˣ →* ℂ, θ (unif v) ∉ T → (nrm v * θ) (unif v) ∉ S ∧ θ (unif v ^ (k + 1)) ∉ S' := by
  refine ⟨(nrm v (unif v) * ·) ⁻¹' S ∪ ⋃ a ∈ S', {x | (X ^ (k + 1) - C a).IsRoot x}, (h.preimage
    (mul_right_injective₀ ((Group.isUnit _).map (nrm v)).ne_zero)).union (h'.biUnion fun a _ =>
      (finite_setOf_isRoot (X_pow_sub_C_ne_zero k.succ_pos a)).countable), fun θ e => ⟨fun a => e (.inl a),
      fun a => e (.inr (Set.mem_biUnion a (by simp)))⟩⟩
variable (ρ : Representation ℂ (GG n v) V) (π : Representation ℂ (Sp n (Fv F v)) V')
variable {ρ π}
theorem exists_ne_zero_functional_apply_eq_zero (x : E2) : ∃ l : E2 →ₗ[ℂ] ℂ, l ≠ 0 ∧ l x = 0 := by
  by_cases h : x 0 = 0
  · exact ⟨LinearMap.proj 0, fun e => by simpa using LinearMap.congr_fun e 1, h⟩
  · exact ⟨x 1 • LinearMap.proj 0 - x 0 • LinearMap.proj 1,
      fun e => h (by simpa using LinearMap.congr_fun e (Pi.single 1 1)), by simp [mul_comm]⟩
theorem zero2 {π1 : Representation ℂ (GG (k + 1) v) V} {π2 : Representation ℂ (GG (k + 1) v) V'} {θ D fl}
    (H : TrilinearFormData π1 π2 (sca θ) D) (I : IsLocallyDiagonalForm π1 π2 D fl) {l : E2 →ₗ[ℂ] ℂ} (h : ∀ y y', l (fl y y') = 0) (y y')
    (φ : SchwartzBruhatSpace (k + 1) v) (e : φ.1 0 = 0) : l (D y y' φ) = 0 := by
  simpa using congrFun (I.zero H (l.smulRight 1) (fun t => (Algebra.commutes (θ t) _).symm) (by simp [h]) y y' φ e) 0
end LocalHarmonicAnalysis.FourierJacobiUniqueness
