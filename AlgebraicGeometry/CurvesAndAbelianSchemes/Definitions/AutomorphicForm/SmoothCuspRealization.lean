import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AutomorphicForm.SmoothAutomorphicFunction
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AutomorphicForm.HeckeEigensystemMap
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.LocalHecke.HeckeCosetSystem

open IsDedekindDomain NumberField MeasureTheory Matrix
open AutomorphicForm HeckeCosetIntegral

noncomputable section

namespace AutomorphicForm

variable (F : Type) [Field F] [NumberField F]

namespace SmoothCusp

def heckeCosetSum {n : ℕ} (reps : Fin n → AdelicGL2 (𝓞 F) F)
    (φ : AdelicGL2 (𝓞 F) F → ℂ) (g : AdelicGL2 (𝓞 F) F) : ℂ :=
  ∑ i, φ (g * reps i)

def IsHeckeCosetEigenfunctionAt (U : Subgroup (AdelicGL2 (𝓞 F) F))
    (gv : AdelicGL2 (𝓞 F) F) (v : HeightOneSpectrum (𝓞 F))
    (φ : AdelicGL2 (𝓞 F) F → ℂ) (c : ℂ) : Prop :=
  ∃ reps : Fin (Ideal.absNorm v.asIdeal + 1) → AdelicGL2 (𝓞 F) F,
    IsHeckeCosetSystem U gv reps ∧
    ∀ g : AdelicGL2 (𝓞 F) F, heckeCosetSum F reps φ g = c * φ g

end SmoothCusp

open SmoothCusp

structure SmoothCuspRealizationAt (pins : CarrierPins F) (Φ : HeckeEigensystem F ℂ) where
  toFun : AdelicGL2 (𝓞 F) F → ℂ
  exists_ne_zero : ∃ g : AdelicGL2 (𝓞 F) F, toFun g ≠ 0
  centralChar : pins.Z →* ℂˣ
  smoothCusp : IsSmoothCuspAutomorphicFnAt F pins centralChar toFun
  level_invariant : ∀ g : AdelicGL2 (𝓞 F) F, ∀ u ∈ pins.U Φ.level, toFun (g * u) = toFun g
  exceptionalSet : Finset (HeightOneSpectrum (𝓞 F))
  hecke_eigen : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ exceptionalSet →
    IsHeckeCosetEigenfunctionAt F (pins.U Φ.level) (pins.gen v) v toFun (Φ.a v)
  central_eigen : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ exceptionalSet →
    ∀ g : AdelicGL2 (𝓞 F) F,
      toFun (centralScalar (𝓞 F) F (Matrix.GeneralLinearGroup.det (pins.gen v)) * g)
        = Φ.b v * toFun g

def smoothCuspNotionOf
    (pins : ∀ (F : Type) [Field F] [NumberField F], CarrierPins F) :
    CuspidalityPredicate ℂ where
  IsCusp := fun F _i1 _i2 Φ => Nonempty (@SmoothCuspRealizationAt F _i1 _i2 (pins F) Φ)

def IsSmoothCuspRealizable (pins : CarrierPins F) (Φ : HeckeEigensystem F ℂ) : Prop :=
  Nonempty (SmoothCuspRealizationAt F pins Φ)

variable {F}

variable (F)

namespace SmoothCusp

end SmoothCusp

variable {F}

example (pins : ∀ (F : Type) [Field F] [NumberField F], CarrierPins F) :
    CuspidalityPredicate ℂ := smoothCuspNotionOf pins

section DegenerateEigensystemExample

variable (F)

def degenerateEigensystem (N : Ideal (𝓞 F)) (hN : N ≠ ⊥) : HeckeEigensystem F ℂ where
  level := N
  level_ne_bot := hN
  a := fun v => ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) + 1
  b := fun _ => 1

@[simp] theorem degenerateEigensystem_a (N : Ideal (𝓞 F)) (hN : N ≠ ⊥)
    (v : HeightOneSpectrum (𝓞 F)) :
    (degenerateEigensystem F N hN).a v = ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) + 1 := rfl

@[simp] theorem degenerateEigensystem_b (N : Ideal (𝓞 F)) (hN : N ≠ ⊥)
    (v : HeightOneSpectrum (𝓞 F)) : (degenerateEigensystem F N hN).b v = 1 := rfl

end DegenerateEigensystemExample

end AutomorphicForm

end
