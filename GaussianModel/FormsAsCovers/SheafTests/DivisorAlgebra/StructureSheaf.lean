import GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.StructureModule
import GaussianModel.AllRanks.Transport.LengthCategory
import GaussianModel.Ramanujan.LengthCategory.LargeCoefficients.Main

noncomputable section
namespace FormsAsCovers.Tests
open Grand Grand.GradedComplexes Grand.Variety RamanujanBound CategoryTheory
open QuaternionForms (Rk)
open GaussianFoundations.Laurent (OpField)
open scoped ENNReal

open Transport ModuleCat.Algebra in
theorem Filtration.Mod.exists_complex {P A Λ M : Type} [Ring A] {Y : Space P} {d : ℕ} {F : Filtration Y d A} [Ring Λ] [Algebra ℚ Λ] [AddCommGroup M] [Module Λ M]
    [Module A M] [SMulCommClass A Λ M] (W : F.Mod Λ M) (H : Y.Convex) (ℓ : QuaternionForms.Gauge Λ)
    (fin : ∀ D, ∀ U ∈ Y.Convex, D ≤ U → ℓ (W.N D) ((W.N D).map (DistribSMul.toLinearMap Λ M F.X.1)) ≠ ∞) (top : ∀ g : Y.under H, ∃ U ∈ Y.Convex, g ≤ U) :
    ∃ (R : Type) (_ : Ring R) (_ : Algebra ℚ R) (_ : BigLength R) (O : (F.axes H).Mod R),
      ∀ g : Y.under H, g.1 ∈ Y.Convex → O.obj.chi g = (ℓ (W.N g) ((W.N g).map (DistribSMul.toLinearMap Λ M F.X.1))).toReal := by
  have len (a : Y.under H) : Transport.size ℓ ((W.graded H).obj a) = _ := (ℓ.top_bot_quotient (W.multiples a)).trans (ℓ.top_comap_subtype ..)
  obtain ⟨ι, _, mem⟩ : ∃ (ι : Type) (_ : Infinite ι), ∀ a, modest ℓ ι ((W.graded H).obj a) := ⟨ℕ ⊕ Σ a : Y.under H, W.Part a, inferInstance, fun a =>
    ⟨let ⟨U, u, l⟩ := top a; len a ▸ fin _ U u l, Cardinal.mk_le_of_injective (f := fun x => .inr ⟨a, x⟩) fun _ _ => by simp⟩⟩
  obtain ⟨C, ⟨Φ⟩⟩ := exists_lenCat ℚ (modest ℓ ι).FullSubcategory
  let E := Transport.inside (modest ℓ ι) (W.graded H) mem
  have good {g} h := good_transfer (M := E) (U := (modest ℓ ι).ι) (W.good (g := g) h) (Φ.toFunctor ⋙ C.enlarge.F)
  refine ⟨C.enlarge.R, inferInstance, inferInstance, inferInstance,
    ⟨_, fin_of_good fun n => ⟨good (g := 0) (zero_mem _) n, (C.enlarge.elen_obj _).trans_ne ENNReal.ofReal_ne_top⟩⟩, fun g h => ?_⟩
  refine (chi_of_good (by simpa only [zero_smul, add_zero] using good h 0)).trans ((congrArg _ (C.enlarge.elen_obj _)).trans ?_)
  rw [ENNReal.toReal_ofReal (len_nonneg _), ← len]
  exact (len_obj Φ.toFunctor _).trans (one_mul _)

namespace Tower
variable {K P P' : Type} [OpField K] {d : ℕ} {T : Tower K d P} {U V : P → ℝ} {L Q : T.Deg}

theorem vol_nonneg (u : T.Near U Q) : 0 ≤ T.vol U := ge_of_tendsto' (T.tendsto u) fun _ => ENNReal.toReal_nonneg

theorem exists_complex [Algebra ℚ K] (H : T.space.Convex) (top : ∀ g : Space.under H, ∃ U ∈ T.space.Convex, g ≤ U) :
    ∃ (R : Type) (_ : _root_.Ring R) (_ : Algebra ℚ R) (_ : BigLength R) (O : (T.whole.axes H).Mod R), ∀ g : Space.under H, g.1 ∈ T.space.Convex → O.obj.chi g = T.vol g := by
  have z (N : Submodule (Coeff K) T.AmbientModule₃) : N.map (DistribSMul.toLinearMap _ _ T.whole.X.1) = ⊥ :=
    eq_bot_iff.2 (Submodule.map_le_iff_le_comap.2 fun v _ => zero_smul T.Ring v)
  obtain ⟨R, _, a, _, O, e⟩ := T.wholeMod.exists_complex H Rk (fun D U ⟨Q, u⟩ l => ne_top_of_le_ne_top ((Rk_limΓ u).trans_ne ENNReal.ofReal_ne_top)
    (Rk.mono (by rintro v (rfl | ⟨_, _, k, p, m⟩); exacts [zero_mem _, limΓ_le k u (p.trans l) m]) bot_le)) top
  refine ⟨R, _, a, _, O, fun g ⟨Q, u⟩ => ?_⟩
  rw [e g ⟨Q, u⟩, z, show T.wholeMod.N g = _ from Γ_eq u, Rk_limΓ u, ENNReal.toReal_ofReal (vol_nonneg u)]

end Tower
end FormsAsCovers.Tests
