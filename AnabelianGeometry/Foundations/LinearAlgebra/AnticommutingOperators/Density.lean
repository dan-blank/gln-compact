import AnabelianGeometry.Foundations.LinearAlgebra.AnticommutingOperators.Commutant
import AnabelianGeometry.Foundations.Statements.CurveModels.Covers

namespace PadicSections.G.LocalCurveModels

namespace AnticommutingDensity

open Module

variable {F L : Type} [Field F] [AddCommGroup L] [Module F L] [FiniteDimensional F L]

theorem dense (A : Subalgebra F (Module.End F L)) [Nontrivial L]
    (hsim : ∀ N : Submodule F L, (∀ f ∈ A, ∀ x ∈ N, f x ∈ N) → N = ⊥ ∨ N = ⊤)
    (hcom : ∀ η : Module.End F L, (∀ f ∈ A, f * η = η * f) → ∃ c : F, η = c • 1) : A = ⊤ := by
  have hs : ∀ (f : A) (x : L), f • x = f.1 x := fun _ _ => rfl
  have _ : IsSimpleModule A L := by
    rw [isSimpleModule_iff]
    refine { exists_pair_ne := ⟨⊥, ⊤, bot_ne_top⟩, eq_bot_or_eq_top := fun N' => ?_ }
    rcases hsim (N'.restrictScalars F) (fun f hf x hx => by
        have := N'.smul_mem (⟨f, hf⟩ : A) hx
        exact this) with h | h
    · left; exact (Submodule.restrictScalars_eq_bot_iff F A L).mp h
    · right; exact (Submodule.restrictScalars_eq_top_iff F A L).mp h
  let scal : F → Module.End A L := fun c =>
    { toFun := fun y => c • y
      map_add' := smul_add c
      map_smul' := fun f y => by
        show c • f.1 y = f.1 (c • y)
        exact (f.1.map_smul c y).symm }
  have _ : Module.Finite (Module.End A L) L := by
    classical
    let bs := Module.finBasis F L
    refine ⟨⟨Finset.univ.image bs, ?_⟩⟩
    rw [eq_top_iff]
    intro x _
    rw [← bs.sum_repr x]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hmem : bs i ∈ Submodule.span (Module.End A L) (↑(Finset.univ.image bs) : Set L) :=
      Submodule.subset_span (by simp)
    have := Submodule.smul_mem _ (scal (bs.repr x i)) hmem
    exact this
  rw [eq_top_iff]
  intro f _
  have hφ : ∀ φ : Module.End A L, ∃ c : F, ∀ x, φ x = c • x := by
    intro φ
    have e : ∀ (c : F) (y : L), c • y = (algebraMap F A c) • y := fun c y => by
      rw [hs]; simp [Algebra.algebraMap_eq_smul_one]
    let φF : Module.End F L :=
      { toFun := φ
        map_add' := φ.map_add
        map_smul' := fun c x => by
          show φ (c • x) = c • φ x
          rw [e, φ.map_smul, ← e] }
    obtain ⟨c, hc⟩ := hcom φF (fun g hg => LinearMap.ext fun x => by
      show g (φ x) = φ (g x)
      exact (φ.map_smul (⟨g, hg⟩ : A) x).symm)
    exact ⟨c, fun x => by
      have := congrArg (fun ψ : Module.End F L => ψ x) hc
      simp only [LinearMap.smul_apply, Module.End.one_apply] at this
      exact this⟩
  let g : L →ₗ[Module.End A L] L :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun φ x => by
        obtain ⟨c, hc⟩ := hφ φ
        show f (φ x) = φ (f x)
        rw [hc, hc, f.map_smul] }
  obtain ⟨r, hr⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective (R := A) (M := L) g
  have hrf : r.1 = f := LinearMap.ext fun x => by
    have := congrArg (fun ψ : Module.End (Module.End A L) L => ψ x) hr
    exact this
  rw [← hrf]; exact r.2

end AnticommutingDensity

end PadicSections.G.LocalCurveModels
